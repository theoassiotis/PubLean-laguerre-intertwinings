# Verification report

## Historical proof checks

On 6 December 2026, before this source package was assembled, the production libraries completed a 4,528-job build. Two Comparator configurations covering nine statements passed statement agreement and the axiom allowlist. Lean default, Lean paranoid, Lean4Lean, Nanoda, Con Leche and Con Ron accepted both solution exports. A separate set of 63 named type and axiom checks passed with Lean 4.35.0 and the same pinned public dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occurred in the recorded axiom closures.

The historical Comparator inputs have the same executable tokens as the included mathematical and Comparator source. Source comments were edited and the Comparator files now live beneath `comparators/`, with an explicit Lake source directory preserving their module names. The historical output retains its original file locations. The raw source bytes and the package's build configuration therefore differ from the historical checked snapshot. [Evidence scope and hashes](verification/evidence/historical.json) · [Comparator output](verification/evidence/historical-comparator.log) · [Build excerpt](verification/evidence/historical-build.log) · [Exact type and axiom output](verification/evidence/historical-statements.log)

The historical launcher initially failed in the direct shell during UID-map setup and in an initial container during the proc mount. A trial package-installation image failed certificate validation. The successful run used the real Bubblewrap sandbox in an offline container, with two CPUs and read-only toolchain and source mounts. The challenge compilation reported exactly nine intentional placeholder warnings and one advisory concerning its `NormNum` import. Both solution builds and both final Comparator verdicts succeeded.

The historical Comparator log copy omits the image-build prefix and retains all output from the first configuration onward. The build copy contains only its final result line. The type/axiom log is unmodified. The metadata records hashes of both the original logs and the included copies. These excerpting choices preserve the relevant successful results and diagnostics.

## Package preparation checks

The lightweight source check on 10 December 2026 passed for 622 payload files, including 592 Lean files and nine challenge statements. This check does not invoke Lean or Comparator.

The lightweight source checker validates the full file inventory and hashes, executable-token contracts, all local import targets, the public dependency pins, the nine statement signatures, the challenge-only placeholder policy, documentation links and historical evidence bindings. Source preservation was compared against the mathematical input before generating the package ledgers. The production source closure contains all 586 mathematical modules reached by the three default roots. Five Comparator modules retain their original module names. [Snapshot source metadata](verification/source.json) · [Lightweight check output](verification/evidence/preparation-check.log)

A fresh clean build of this packaged snapshot, compilation of its new verification consumer and Comparator replay from the adapted layout have not been performed. The historical checks establish the recorded input statements and proofs. The lightweight preparation checks establish source preservation and packaging consistency. Full execution of the packaged build and scripts is a subsequent verification step. [Reproduction commands](VERIFICATION.md)
