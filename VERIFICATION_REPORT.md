# Verification report

## Historical proof checks

On 6 December 2026, before this source package was assembled, the production libraries completed a 4,528-job build. Two Comparator configurations covering nine statements passed statement agreement and the axiom allowlist. Lean default, Lean paranoid, Lean4Lean, Nanoda, Con Leche and Con Ron accepted both solution exports. A separate set of 63 named type and axiom checks passed with Lean 4.35.0 and the same pinned public dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occurred in the recorded axiom closures.

The historical Comparator inputs have the same executable tokens as the included mathematical and Comparator source. Source comments were edited and the Comparator files now live beneath `comparators/`, with an explicit Lake source directory preserving their module names. The historical output retains its original file locations. The raw source bytes and the package's build configuration therefore differ from the historical checked snapshot. [Evidence scope and hashes](verification/evidence/historical.json) · [Comparator output](verification/evidence/historical-comparator.log) · [Build excerpt](verification/evidence/historical-build.log) · [Exact type and axiom output](verification/evidence/historical-statements.log)

The historical launcher initially failed in the direct shell during UID-map setup and in an initial container during the proc mount. A trial package-installation image failed certificate validation. The successful run used the real Bubblewrap sandbox in an offline container, with two CPUs and read-only toolchain and source mounts. The challenge compilation reported exactly nine intentional placeholder warnings and one advisory concerning its `NormNum` import. Both solution builds and both final Comparator verdicts succeeded.

The historical Comparator log copy omits the image-build prefix and retains all output from the first configuration onward. The build copy contains only its final result line. The type/axiom log is unmodified. The metadata records hashes of both the original logs and the included copies. These excerpting choices preserve the relevant successful results and diagnostics.

## Package preparation checks

The lightweight source check on 10 December 2026 passed for 622 payload files, including 592 Lean files and nine challenge statements. This check does not invoke Lean or Comparator.

The lightweight source checker validates the full file inventory and hashes, executable-token contracts, all local import targets, the public dependency pins, the nine statement signatures, the challenge-only placeholder policy, documentation links and historical evidence bindings. Source preservation was compared against the mathematical input before generating the package ledgers. The production source closure contains all 586 mathematical modules reached by the three default roots. Five Comparator modules retain their original module names. [Snapshot source metadata](verification/source.json) · [Lightweight check output](verification/evidence/preparation-check.log)

## Clean-checkout compilation

On 10 December 2026, source commit `6c256e5c3f78a6427e1bda366317191f63555852` (tree `ed8fbcda2c64436847819bfdc7a9aae80b86316e`) was checked in a fresh Linux x86_64 checkout. Lean was 4.35.0, compiler revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Lake 5.0.0 and the unchanged dependency manifest. CPU affinity was limited to two cores and `LEAN_NUM_THREADS=2`.

The checkout initially had no `.lake` directory. All nine public dependency repositories were fetched at their exact pinned revisions. The public Mathlib cache supplied 3,924 dependency files for the recorded roots. No project artifacts or companion checkout was supplied. All 586 production modules were compiled freshly, with no project-module replay lines. Both solution interfaces and the exact-type verification consumer also compiled. Its nine named transitive axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

| Command | Exit status | Elapsed seconds |
|---|---|---|
| `lake exe cache get` with the 166 recorded Mathlib roots | 0 | 39.742 |
| `lake build` | 0 | 725.322 |
| `lake build PaperComparator.Solution PaperComparator.Generators.Solution` | 0 | 7.732 |
| `lake env lean --trust=0 -DautoImplicit=false verification/Check.lean` | 0 | 3.308 |

The exact commands, dependency revisions, timestamps and log hashes are in [the compilation record](verification/evidence/cloud-build.json). The complete command outputs are retained without excerpting or redaction: [production build](verification/evidence/cloud-build.log), [solution interfaces](verification/evidence/cloud-solutions.log), and [exact-type consumer and axiom reports](verification/evidence/cloud-consumer.log). The [source and axiom-log check](verification/evidence/cloud-source-check.log) checks the resulting inventory, preserved contracts, evidence bindings and named axiom allowlist. The earlier 622-file preparation log refers to the source snapshot before these additional evidence files.

The source, theorem statements, proofs, imports, toolchain, dependency pins, Lake configuration and Comparator configurations are unchanged from the tested source commit. The subsequent documentation commit adds this report, evidence and refreshed file hashes. No new Comparator run, independent kernel check or proof-export replay was performed. The historical results above retain their original scope. Compilation does not itself establish correspondence with the paper. [Reproduction commands](VERIFICATION.md)
