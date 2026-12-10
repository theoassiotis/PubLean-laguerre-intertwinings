"""Validate the Laguerre/Jacobi source snapshot without invoking Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tomllib
from urllib.parse import urlsplit, unquote
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization.')
ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def load(name):
    return json.loads((ROOT / name).read_text())

def payload():
    paths = []
    for path in ROOT.rglob('*'):
        rel = path.relative_to(ROOT)
        if any(p in {'.lake', '.git', '__pycache__'} for p in rel.parts):
            continue
        assert not path.is_symlink(), rel
        if path.is_file():
            paths.append(path)
    return paths

def validate():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        assert re.fullmatch('[0-9a-f]{64}', digest) and name not in expected
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT) and path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    files = payload()
    actual = {p.relative_to(ROOT).as_posix() for p in files}
    assert actual == set(expected) | {'verification/files.sha256'}, 'Inventory mismatch'
    assert not (ROOT / '.github').exists()
    ledger = load('verification/lean-sources.json')
    lean = {p.relative_to(ROOT).as_posix() for p in files if p.suffix == '.lean'}
    assert lean == set(ledger), 'Lean inventory mismatch'
    modules = {name[:-5].replace('/', '.'): name for name in lean if not name.startswith(('comparators/', 'verification/'))}
    modules.update({name[len('comparators/'):-5].replace('/', '.'): name for name in lean if name.startswith('comparators/')})
    holes = []
    for name in sorted(lean):
        text = (ROOT / name).read_text()
        assert token_hash(text) == ledger[name]['executable_token_sha256'], name
        assert hashlib.sha256(text.encode()).hexdigest() == ledger[name]['sha256'], name
        code = ''.join(part if kind != 'comment' else '\n' * part.count('\n') + ' ' for kind, part in spans(text))
        for imported in re.findall(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', code):
            assert imported in modules or imported.startswith('Mathlib.'), (name, imported)
        for kind, part in spans(text):
            if kind == 'identifier' and part in {'sorry', 'admit', 'axiom', 'sorryAx'}:
                holes.append((name, part))
    allowed_holes = {'comparators/PaperComparator/Challenge.lean': 7,
                     'comparators/PaperComparator/Generators/Challenge.lean': 2}
    assert len(holes) == 9 and all(word == 'sorry' and name in allowed_holes for name, word in holes), holes
    for name, count in allowed_holes.items():
        assert sum(path == name for path, _ in holes) == count
    source = load('verification/source.json')
    assert (ROOT / 'lean-toolchain').read_text().strip() == source['lean'] == 'leanprover/lean4:v4.35.0'
    lock = load('lake-manifest.json')
    pins = {p['name']: p['rev'] for p in lock['packages']}
    assert pins == {p['name']: p['rev'] for p in source['external_packages']}
    for package in lock['packages']:
        assert package['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', package['rev'])
        assert urlsplit(package['url']).netloc == 'github.com'
        assert urlsplit(package['url']).path.split('/')[1] in {'leanprover', 'leanprover-community'}
    config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
    assert config['defaultTargets'] == ['LaguerrePilot', 'LaguerreGeneral', 'LaguerreEvolution']
    assert config['lean_lib'][-1]['srcDir'] == 'comparators'
    statements = load('verification/statements.json')['statements']
    names = {s['declaration'] for s in statements}
    assert len(names) == 9
    configs = [load('comparators/PaperComparator/comparator.json'), load('comparators/PaperComparator/Generators/comparator.json')]
    assert set().union(*(set(c['theorem_names']) for c in configs)) == names
    for cfg in configs:
        assert set(cfg['permitted_axioms']) == ALLOWED_AXIOMS and not cfg.get('definition_names')
        for field in ['challenge_module', 'solution_module']:
            assert cfg[field] in modules
    for item in statements:
        short = item['declaration'].split('.')[-1]
        signature = re.search(r'^theorem ' + short + r'\b.*?(?= :=)', (ROOT / item['challenge']).read_text(), re.M | re.S)[0]
        assert token_hash(signature) == item['signature_token_sha256'] == token_hash(item['signature'])
    historical = load('verification/evidence/historical.json')
    for path, token in historical['historical_input_token_hashes'].items():
        assert token == ledger[path]['executable_token_sha256'], path
    for excerpt in historical['excerpts']:
        assert hashlib.sha256((ROOT / 'verification/evidence' / excerpt['file']).read_bytes()).hexdigest() == excerpt['included_sha256']
    for path in files:
        if path.suffix == '.md':
            for link in re.findall(r'\]\(([^() ]+)\)', path.read_text()):
                url = urlsplit(link)
                if not url.scheme and url.path:
                    assert (path.parent / unquote(url.path)).exists(), (path, link)
        if path.name != 'check.py':
            text = path.read_text()
            assert not re.search(r'/workspace/|/home/\w|github[.]com/[^/ ]+/lean-|\b(?:TODO|FIXME)\b', text), path
    print(f'PASS inventory and hashes ({len(files)} files), Lean contracts ({len(lean)}), import completeness, public pins, nine statements, isolated challenge holes, historical evidence binding and documentation links.')

def axiom_log(path):
    text = Path(path).read_text()
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    needed = {s['declaration'] for s in load('verification/statements.json')['statements']}
    found = set()
    for name, raw in reports:
        assert {a.strip() for a in raw.split(',') if a.strip()} <= ALLOWED_AXIOMS, (name, raw)
        found.add(name)
    assert needed <= found, ('Missing axiom reports', sorted(needed - found))
    assert not re.search(r'(^|: )(warning|error):', text, re.M)
    print('PASS named transitive axiom reports.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axiom_log(args.axiom_log)
