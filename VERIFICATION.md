# Verification

Use Lean 4.35.0, Python 3.11 or later, Git and the exact public dependency revisions. `lake exe cache get` provisions the Mathlib cache. `lake build` builds the three production libraries. [Historical results and current snapshot checks](VERIFICATION_REPORT.md)

`python3 verification/check.py` performs lightweight inventory, hash, source-contract, import, dependency-pin and challenge-placeholder checks. It does not invoke Lean. `verification/files.sha256` lists every payload file except itself. `verification/lean-sources.json` records raw and executable-token hashes, and `verification/statements.json` records the nine challenge signatures.

For full verification, run:

```sh
./scripts/verify.sh
./scripts/verify-comparator.sh --paranoid
```

The first command validates the source inventory, builds the library and both solution interfaces, and compiles `verification/Check.lean` to consume the statements and print their transitive axiom dependencies. The axiom policy permits `propext`, `Classical.choice`, and `Quot.sound`. The second runs the two actual Comparator configurations with Bubblewrap and all six bundled kernels. These commands are intended for a provisioned Linux environment and may be expensive. No automation workflows are included.

Comparator requires Bubblewrap support for Linux namespaces. In environments using the supported offline Docker arrangement, use `./scripts/verify-comparator.sh --docker --paranoid`. This uses the pinned base image, read-only source and toolchain mounts, and a writable `.lake` directory. Dependency artifacts must be provisioned first. [Launcher](scripts/verify-comparator.sh)

The main challenge trusts the concrete Brownian construction, source kernels, link and ensemble definitions imported by `comparators/PaperComparator/Definitions.lean`. Its transitive construction imports include the separately checked generator results. The generator challenge imports only `LaguerreGeneral.Definitions` and its dependencies. Each challenge asserts that its own target proof names are absent. The solution adapters use the existing formalisation at the exact types. Nine intentional theorem placeholders occur only in the two challenge files.

Evidence copies under `verification/evidence/` are labelled by their source snapshot and scope. The historical log uses the original `PaperComparator/` file location. Lake's source-directory adaptation preserves the Lean module names and configuration semantics. [Evidence record](verification/evidence/historical.json)
