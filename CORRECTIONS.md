# Corrections, conventions and alternative arguments

## C01 — Other-particle index and second partials

In (1), (2), (4), (5), (10) and (12), the interaction sum prints an unbound upper index k inside an n-particle formula. The implementation sums over all j≠i in `Fin n`. Displays (4), (5), (10) and (12) write ∂/∂zᵢ². The implementation uses the second partial ∂²/∂zᵢ². The coefficients ½σ² from the SDEs give 2xᵢ and 2xᵢ(1−xᵢ). These conventions are explicit in `LaguerreGeneral/Frozen/Partial.lean` and the generator and operator definitions. They preserve the intended statements of Theorem 1.1.

## C02 — Equation (6) at coincident upper particles

Section 1 introduces (6) on weakly ordered upper rows as a conditional probability density. A repeated adjacent upper pair forces a lower coordinate onto a Lebesgue-null slice, so a Lebesgue density restricted to that fibre cannot have mass one. The density is used for strictly ordered upper rows. The link on all weak rows is its unique weakly continuous probability extension, proved in `DixonAndersonBoundaryExtension.lean` and `DixonAndersonNonnegativeContinuity.lean` under `LaguerreEvolution/Internal/`. At a fully collapsed row the law is a point mass. This supplies the interpretation needed by (7) and (8) for coincident starts. The upper ensemble in (9) is concentrated on strict interior rows, so the distinction has zero measure there.

## C03 — Jack eigenfunction characterization in Section 2

The eigenvalue and scalar normalization in `S2.p1.1`–`S2.p1.2` and the display after (10) do not determine a unique symmetric polynomial. At n=3, θ=1, write mλ for the monomial symmetric polynomial. Both 144(m₃₃₀+m₃₂₁+m₂₂₂) and 144(m₄₁₁+m₃₂₁+m₂₂₂) have eigenvalue 30 for (10), homogeneous degree six, and value 1440 at (1,1,1), satisfying the fixed label (3,3) scalar normalization. They are distinct. A canonical Jack construction needs further characterization. This library proves generator intertwining directly for all symmetric polynomials in `LaguerreGeneral/Frozen/LaguerreIntertwining.lean` and `JacobiIntertwining.lean`. The normalized Jack identities are outside its scope. Theorem 1.1 and Corollary 1.4 retain their stated parameter ranges.

## C04 — Lowering conventions and Step 1 coefficient displays

Section 2, `S2.p1.5`, says a reduced partition must remain “non-decreasing”, whereas partitions are defined as non-increasing. The intended legal lowering preserves non-increasing order. In (23) and `S3.Ex15`, the first lower-level B₂ coefficient prints the denominator Jλ₍ᵢ₎(1ₙ₊₁;θ). Formula (15) and the final RHS coefficient `S3.Ex19` require Jλ₍ᵢ₎(1ₙ;θ). Applying the link multiplies the polynomial by its link scalar and leaves its normalization denominator unchanged. At n=1, λ=(2), the printed denominator changes a nonzero coefficient by a factor of two.

The ratio in `S3.Ex17` divides by 4θ|λ| and excludes the empty partition unless treated separately. The uncancelled eigenvalue-shift equation covers the constant test. The polynomial proofs include constants and bypass these Jack coefficient expansions. These issues affect the printed intermediate argument, with no alteration to the main theorem conclusions.

## C05 — Step 2 trace calculation

`S3.Ex27` prints √(dXᵢ(t)) in the trace noise. Summing (1) gives √(Xᵢ(t)). The normalized Brownian integrand in `S3.Ex29` additionally needs a convention when the trace is zero. For n=1, d=0, and zero start, that event can persist. The implementation derives the trace drift θn(d+2(n−1)) and exponential bounds directly from coordinate integrals and factorial moment estimates in `LaguerreTraceAlgebra.lean`, `LaguerreTraceSource.lean`, and `LaguerreTraceExponentialMoment.lean`. It avoids division by the trace. The needed exponential integrability is proved, while the scalar BESQ identification is outside the formalised scope.

## C06 — Step 4 symmetrization and invariant-law proof

The notation in `S3.Ex36` is interpreted as the uniform average of all permutation pushforwards, with multiplicities at ties. `permutationMeasure` in `OrderedNonnegativeMomentDeterminacy.lean` preserves mass at collapsed rows under this interpretation. Jacobi determinacy instead follows from compact polynomial approximation.

The stationary Jacobi law is proved through weighted polynomial integration by parts and a constants-only generator nullspace in `JacobiEnsembleStationarity.lean`, rather than through the smooth positive transition density cited before Corollary 1.4. This proves stationary uniqueness for positive a,b and β≥1, including the range required for (9). The smooth transition-density assertion is outside the formalised scope.
