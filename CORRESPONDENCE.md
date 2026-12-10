# Paper correspondence

The mathematical source is arXiv:1609.03764v3, dated 14 February 2019. Set θ=β/2. Names in this table have prefix `PaperComparator.` and refer to the challenge/solution interfaces. Their production declarations have the same final component under `LaguerreGeneral.Internal`, except (21) and (22), whose production declarations are under `LaguerreGeneral`. The full signatures are recorded in [the statement ledger](verification/statements.json).

| Paper result | Comparator declaration | Exact scope |
|---|---|---|
| Theorem 1.1 (7) | `canonical_laguerre_kernel_intertwining` | Equality of actual Markov kernels on the weak ordered nonnegative chamber. All `T ≥ 0`, `d ≥ 2`, `θ ≥ 1/2`. The upper level has `n+1` particles and parameter `d−2`. |
| Theorem 1.1 (8) | `canonical_jacobi_kernel_intertwining` | Equality of actual Markov kernels on the weak ordered cube. All `T ≥ 0`, `a,b ≥ 1`, `θ ≥ 1/2`. Upper parameters `a−1,b−1`. |
| Corollary 1.4 (9) | `jacobi_ensemble_intertwining` | The Dixon–Anderson image of the upper ensemble with parameters `a−1,b−1` equals the lower ensemble. `a,b > 1`, `θ ≥ 1/2`. |
| Equation (3), density | `eq3_normalized_density_on_closedChamber` | Ambient pushforward equals the literal normalized density against restricted product Lebesgue measure on the closed ordered cube. Formula identity for real `a,b,β`. Probability interpretation uses positive shapes. |
| Equation (3), normalizer | `eq3_normalizing_constant_on_closedChamber` | The normalizer is the integral of the literal weight on the closed ordered cube, with the same formula domain as the density. |
| Section 1, stationarity | `jacobiEnsembleMeasure_stationary` | Invariance of the law in (3) under the canonical kernel at each `T ≥ 0`, for `a,b > 0` and `θ ≥ 1/2`. |
| Section 1, stationary uniqueness | `jacobiEnsembleMeasure_unique_stationary` | In the same parameter range, every probability measure on the weak ordered cube invariant under the canonical kernel at **every** nonnegative time equals the ensemble. Probability and invariance are the explicit comparison hypotheses. |
| Step 1 (21) | `laguerre_intertwining_symmetricPolynomial` | All-symmetric-polynomial form, at every strictly ordered nonnegative upper row, `n > 0`, `β ≥ 1`, `θ = β/2`, `d ≥ 2`. |
| Step 1 (22) | `jacobi_intertwining_symmetricPolynomial` | Same polynomial class, at every strictly ordered upper row in the closed unit cube, `n > 0`, `β ≥ 1`, `θ = β/2`, `a,b ≥ 1`. |


## Mathematical objects

`Fin n → ℝ` represents an n-particle vector. The state subtypes encode weak order and the nonnegative half-line or the closed unit interval. Kernel composition `Λ ∘ₖ P` applies P first. The ensemble identity uses measure composition `Λ ∘ₘ μ`. Product Lebesgue measure supplies the density reference measure without an additional factorial on the ordered chamber.

`LaguerreGeneral.dixonAndersonDensityExpr` spells out (6), including its Gamma prefactor and Vandermonde powers. `dixonAndersonBoundaryKernel_strict` and `dixonAndersonNonnegativeKernel_strict` identify it with the two actual links on strict rows. The continuous extension covers repeated upper particles and remains supported on interlacing lower rows.

`exists_faithful_filtered_brownian_basis` constructs the probability space and finite Brownian driver family in each dimension. `exists_weak_start_laguerre_source_sde` and `exists_weak_start_jacobi_source_sde` construct adapted global continuous paths from weak initial rows. A single probability-one event carries strict order at every positive time and the all-time integral equation. The canonical kernel statements have no supplied Brownian-basis or SDE-solution hypothesis.

The uniqueness comparisons use ordered continuous solutions with almost-everywhere separation in positive time, interval-integrable drift and actual finite-horizon L² residual integrals. `jacobi_synchronous_pathwise_unique` states same-driver indistinguishability. `laguerre_synchronous_l1_contraction` gives the zero-initial-distance comparison from which indistinguishability follows by continuity. General competitors specified solely by arbitrary local stochastic integrals require an additional interface adapter.

The affine pilot `LaguerrePilot.laguerre_intertwining_affine` proves both generator expressions equal c₁θd under the image of Beta(θ,θ) by x₁+(x₂−x₁)U, with 0≤x₁<x₂. `affineBetaMeasure_eq_dixonAnderson21` identifies its law with (6). The ambient ordinary derivatives permit endpoint starts.

## Supporting results and omissions

- Equations (4), (5), (10)–(13) are explicit differential expressions. Equations (19), (20) are `laguerre_decomposition` and `jacobi_decomposition`. The formal differential expressions are not closed-operator domain assertions.
- `laguerreSourceTransitionKernel_exponential_integrable` proves a positive exponential trace moment. `HasUniformExponentialTraceMoments` has order ∀T ∃ε>0 ∃M ∀t≤T. It does not claim one ε works for all horizons. Summed coordinate stochastic integrals give the trace equation. Identification with a scalar squared-Bessel process is outside the formalised scope.
- The actual moment ODE and finite-dimensional exponential prove the symmetric-polynomial evolution identities in (24)–(27). Algebraic polynomial-flow declarations allow all real times and signed nodes. The stochastic kernels use nonnegative time and physical states.
- Compact symmetric-moment determinacy proves the Jacobi measure equality. Permutation averaging and exponential determinacy prove the noncompact Laguerre equality. The optional square-root exponential determinacy criterion in Step 4 is outside the checked scope.
- Transition laws are jointly weakly continuous in time and starting state. The chosen SDE approximants have almost-sure local uniform state convergence from summable increment bounds, and fixed-time mean-square noise convergence. No total-variation convergence or C₀ operator-norm continuity is claimed.
- The normalized Jack family, its lowering and binomial identities (14)–(18), and the Jack spanning theorem are outside this formalisation. The proofs work directly with symmetric polynomials.
- Remark 1.2 is covered at the level of β=2 abstract kernel identities. Identification with explicit Karlin–McGregor determinant kernels and matrix eigenvalue models is outside the scope.
- The reflecting multilevel coupling in Remark 1.3 remains conjectural in the source and is outside the formalised scope. Smooth positive transition densities and the unit-time Laguerre ensemble identification are also outside the proved results.

The paper has three sections and no appendix. [Corrections and alternative arguments](CORRECTIONS.md)
