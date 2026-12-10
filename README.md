# Laguerre and Jacobi intertwinings in Lean

Lean 4 formalisation of *Intertwinings for general β-Laguerre and β-Jacobi processes*, arXiv:1609.03764v3, 14 February 2019.

Theorem 1.1 is proved as equality of Markov kernels for β≥1, d≥2 and a,b≥1, with shifts d−2 and a−1,b−1 between adjacent particle levels. Corollary 1.4 identifies the corresponding Jacobi ensemble measures. The probability spaces, singular SDE solutions and transition kernels are constructed. The two-to-one affine calculation and the generator intertwinings for symmetric polynomials are included.

At coincident upper particles the Dixon–Anderson link is its unique weakly continuous probability extension. The literal density agrees on strictly ordered rows. [Paper correspondence](CORRESPONDENCE.md) · [Mathematical corrections and conventions](CORRECTIONS.md)

Install the pinned toolchain through Elan and obtain the public dependency cache, then run:

```sh
lake exe cache get
lake build
python3 verification/check.py
./scripts/verify.sh
./scripts/verify-comparator.sh --paranoid
```

The verification commands run locally and can be expensive. Comparator requires Linux and Bubblewrap. An offline Docker launcher is available with `--docker --paranoid`. [Verification instructions](VERIFICATION.md) · [Verification results and evidence scope](VERIFICATION_REPORT.md)

The root modules are `LaguerrePilot`, `LaguerreGeneral` and `LaguerreEvolution`. Preserve their existing names when importing this library. [Dependencies](DEPENDENCIES.md) · [References](REFERENCES.md)

Licensed under the Apache License, Version 2.0. [License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
