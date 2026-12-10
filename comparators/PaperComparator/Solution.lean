import PaperComparator.Definitions
import LaguerreEvolution.Internal.CanonicalSourceKernels
import LaguerreEvolution.Internal.JacobiEnsembleIntertwining
import LaguerreEvolution.Internal.JacobiEnsembleChamberMeasure
import LaguerreEvolution.Internal.JacobiEnsembleStationarity

open MeasureTheory ProbabilityTheory LaguerreGeneral LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators

namespace PaperComparator

/-- Theorem 1.1, equation (7). -/
theorem canonical_laguerre_kernel_intertwining (n : ℕ)
    (d θ : ℝ) (hd : 2 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      canonicalLaguerreTransitionKernel (n+1) (d-2) θ (sub_nonneg.mpr hd) hθ T =
    canonicalLaguerreTransitionKernel n d θ (le_trans (by norm_num : (0 : ℝ) ≤ 2) hd) hθ T ∘ₖ
      dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) :=
  LaguerreGeneral.Internal.canonical_laguerre_kernel_intertwining n d θ hd hθ T

/-- Theorem 1.1, equation (8). -/
theorem canonical_jacobi_kernel_intertwining (n : ℕ)
    (a b θ : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      canonicalJacobiTransitionKernel (n+1) (a-1) (b-1) θ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) hθ T =
    canonicalJacobiTransitionKernel n a b θ (le_trans (by norm_num : (0 : ℝ) ≤ 1) ha)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) hb) hθ T ∘ₖ
      dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) :=
  LaguerreGeneral.Internal.canonical_jacobi_kernel_intertwining n a b θ ha hb hθ T

/-- Corollary 1.4, equation (9). -/
theorem jacobi_ensemble_intertwining (n : ℕ) (a b θ : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hθ : (1 / 2 : ℝ) ≤ θ) :
    dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hθ) ∘ₘ
      jacobiEnsembleMeasure (n + 1) (a - 1) (b - 1) θ = jacobiEnsembleMeasure n a b θ :=
  LaguerreGeneral.Internal.jacobi_ensemble_intertwining n a b θ ha hb hθ

/-- Equation (3), ambient normalized density. -/
theorem eq3_normalized_density_on_closedChamber (n : ℕ) (a b β : ℝ) :
    (jacobiEnsembleMeasure n a b (β / 2)).map
        (Subtype.val : orderedUnitCube n → Fin n → ℝ) =
      (jacobiEnsembleMass n a b (β / 2))⁻¹ •
        (volume.restrict (orderedUnitCube n)).withDensity (fun x => ENNReal.ofReal
          ((∏ i, (x i) ^ (β / 2 * a - 1) * (1 - x i) ^ (β / 2 * b - 1)) *
            ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ β)) :=
  LaguerreGeneral.Internal.eq3_normalized_density_on_closedChamber n a b β

/-- Equation (3), integral normalizer. -/
theorem eq3_normalizing_constant_on_closedChamber (n : ℕ) (a b β : ℝ) :
    jacobiEnsembleMass n a b (β / 2) =
      ∫⁻ x in orderedUnitCube n, ENNReal.ofReal
        ((∏ i, (x i) ^ (β / 2 * a - 1) * (1 - x i) ^ (β / 2 * b - 1)) *
          ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ β) :=
  LaguerreGeneral.Internal.eq3_normalizing_constant_on_closedChamber n a b β

/-- Stationarity of the law in equation (3). -/
theorem jacobiEnsembleMeasure_stationary (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ) (T : ℝ≥0) :
    canonicalJacobiTransitionKernel n a b θ ha.le hb.le hθ T ∘ₘ jacobiEnsembleMeasure n a b θ =
      jacobiEnsembleMeasure n a b θ :=
  LaguerreGeneral.Internal.jacobiEnsembleMeasure_stationary n a b θ ha hb hθ T

/-- Uniqueness among stationary probability laws. -/
theorem jacobiEnsembleMeasure_unique_stationary (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (μ : Measure (orderedUnitCube n)) [IsProbabilityMeasure μ]
    (hμ : ∀ T : ℝ≥0, canonicalJacobiTransitionKernel n a b θ ha.le hb.le hθ T ∘ₘ μ = μ) :
    μ = jacobiEnsembleMeasure n a b θ :=
  LaguerreGeneral.Internal.jacobiEnsembleMeasure_unique_stationary n a b θ ha hb hθ μ hμ

end PaperComparator
