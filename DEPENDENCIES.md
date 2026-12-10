# Dependencies

Lean is pinned to `leanprover/lean4:v4.35.0`. The compiler revision is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Lake configuration uses TOML and retains package name `laguerrePilot` and the three default libraries. The check library keeps the module prefix `PaperComparator` through `srcDir = "comparators"`.

| Public package | Fixed revision |
|---|---|
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

All external source URLs and complete revisions are recorded in [the Lake manifest](lake-manifest.json). The only direct external dependency is Mathlib. These public dependencies may be fetched by Lake without access to companion repositories.

The five locality and time-shift source files in `LaguerreEvolution/Internal/` contain the required companion-derived mathematics in full. They depend on this library's own stochastic calculus and the pinned Mathlib. Their existing namespaces and import paths are preserved. There are no local path packages or further companion source trees to fetch. [Source notices](THIRD_PARTY_NOTICES.md)

The source inventory checks every local import and the pinned package list. [Source metadata](verification/source.json)
