import PaperComparator.Solution
import PaperComparator.Generators.Solution

open MeasureTheory ProbabilityTheory LaguerreGeneral LaguerreGeneral.Internal PaperComparator
open scoped NNReal ENNReal BigOperators

namespace PaperComparator.ReleaseChecks

/-- Theorem 1.1, equation (7). -/
example (n : ℕ)
    (d θ : ℝ) (hd : 2 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      canonicalLaguerreTransitionKernel (n+1) (d-2) θ (sub_nonneg.mpr hd) hθ T =
    canonicalLaguerreTransitionKernel n d θ (le_trans (by norm_num : (0 : ℝ) ≤ 2) hd) hθ T ∘ₖ
      dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) :=
  LaguerreGeneral.Internal.canonical_laguerre_kernel_intertwining n d θ hd hθ T

/-- Theorem 1.1, equation (8). -/
example (n : ℕ)
    (a b θ : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      canonicalJacobiTransitionKernel (n+1) (a-1) (b-1) θ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) hθ T =
    canonicalJacobiTransitionKernel n a b θ (le_trans (by norm_num : (0 : ℝ) ≤ 1) ha)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) hb) hθ T ∘ₖ
      dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) :=
  LaguerreGeneral.Internal.canonical_jacobi_kernel_intertwining n a b θ ha hb hθ T

/-- Corollary 1.4, equation (9). -/
example (n : ℕ) (a b θ : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hθ : (1 / 2 : ℝ) ≤ θ) :
    dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hθ) ∘ₘ
      jacobiEnsembleMeasure (n + 1) (a - 1) (b - 1) θ = jacobiEnsembleMeasure n a b θ :=
  LaguerreGeneral.Internal.jacobi_ensemble_intertwining n a b θ ha hb hθ

/-- Equation (3), ambient normalized density. -/
example (n : ℕ) (a b β : ℝ) :
    (jacobiEnsembleMeasure n a b (β / 2)).map
        (Subtype.val : orderedUnitCube n → Fin n → ℝ) =
      (jacobiEnsembleMass n a b (β / 2))⁻¹ •
        (volume.restrict (orderedUnitCube n)).withDensity (fun x => ENNReal.ofReal
          ((∏ i, (x i) ^ (β / 2 * a - 1) * (1 - x i) ^ (β / 2 * b - 1)) *
            ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ β)) :=
  LaguerreGeneral.Internal.eq3_normalized_density_on_closedChamber n a b β

/-- Equation (3), integral normalizer. -/
example (n : ℕ) (a b β : ℝ) :
    jacobiEnsembleMass n a b (β / 2) =
      ∫⁻ x in orderedUnitCube n, ENNReal.ofReal
        ((∏ i, (x i) ^ (β / 2 * a - 1) * (1 - x i) ^ (β / 2 * b - 1)) *
          ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ β) :=
  LaguerreGeneral.Internal.eq3_normalizing_constant_on_closedChamber n a b β

/-- Stationarity of the law in equation (3). -/
example (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ) (T : ℝ≥0) :
    canonicalJacobiTransitionKernel n a b θ ha.le hb.le hθ T ∘ₘ jacobiEnsembleMeasure n a b θ =
      jacobiEnsembleMeasure n a b θ :=
  LaguerreGeneral.Internal.jacobiEnsembleMeasure_stationary n a b θ ha hb hθ T

/-- Uniqueness among stationary probability laws. -/
example (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (μ : Measure (orderedUnitCube n)) [IsProbabilityMeasure μ]
    (hμ : ∀ T : ℝ≥0, canonicalJacobiTransitionKernel n a b θ ha.le hb.le hθ T ∘ₘ μ = μ) :
    μ = jacobiEnsembleMeasure n a b θ :=
  LaguerreGeneral.Internal.jacobiEnsembleMeasure_unique_stationary n a b θ ha hb hθ μ hμ

end PaperComparator.ReleaseChecks

namespace PaperComparator.ReleaseChecks

/-- Equation (21), symmetric-polynomial form. -/
example
    (n : ℕ) (hn : 0 < n) (β θ d : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (hd : 2 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x)
    : laguerreGeneratorExpr (n + 1) (d - 2) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ
        (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x :=
  LaguerreGeneral.laguerre_intertwining_symmetricPolynomial n hn β θ d hβ hθ hd p hp x hx0 hxs

/-- Equation (22), symmetric-polynomial form. -/
example
    (n : ℕ) (hn : 0 < n) (β θ a b : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hxs : StrictMono x)
    : jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ
        (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x :=
  LaguerreGeneral.jacobi_intertwining_symmetricPolynomial n hn β θ a b hβ hθ ha hb p hp x hx0 hx1 hxs

end PaperComparator.ReleaseChecks

#print axioms PaperComparator.canonical_laguerre_kernel_intertwining
#print axioms PaperComparator.canonical_jacobi_kernel_intertwining
#print axioms PaperComparator.jacobi_ensemble_intertwining
#print axioms PaperComparator.eq3_normalized_density_on_closedChamber
#print axioms PaperComparator.eq3_normalizing_constant_on_closedChamber
#print axioms PaperComparator.jacobiEnsembleMeasure_stationary
#print axioms PaperComparator.jacobiEnsembleMeasure_unique_stationary
#print axioms PaperComparator.laguerre_intertwining_symmetricPolynomial
#print axioms PaperComparator.jacobi_intertwining_symmetricPolynomial
