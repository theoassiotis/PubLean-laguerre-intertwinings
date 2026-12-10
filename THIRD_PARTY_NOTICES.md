# Third-party notices

This source distribution is licensed under the Apache License, Version 2.0. The full terms are in [LICENSE](LICENSE).

The deterministic time-shift and locality proofs in `LaguerreEvolution/Internal/LocalItoLocality.lean` and `ItoTimeShift{Base,Density,Bounded,}.lean` incorporate source developed for the companion formalisation of the matrix Bougerol identity. The namespace and imports were adapted to this library. The bounded terminal bridge uses the existing terminal integral construction. These files are distributed in full under this package's Apache License 2.0. No separate copyright or licence notice was present in the companion inputs.

The verification lexer is adapted from the Apache-2.0 Ehrhart-polynomial formalisation. It handles Lean strings, quoted identifiers and nested comments. The mathematical library and other pinned public dependencies retain their respective licences and attributions in their external source distributions. Their source is not redistributed here. [Ehrhart source](https://github.com/theoassiotis/PubLean-Ehrhart-poly/tree/03fed9a7d6ff6f15e8870688104dfcc7b9973e9c) · [Dependency list](DEPENDENCIES.md)

Historical checker output names Lean, Lean4Lean, Nanoda, Con Leche and Con Ron to identify the actual checking programs. These checker binaries are external tools supplied with the pinned Lean release and are not redistributed.
