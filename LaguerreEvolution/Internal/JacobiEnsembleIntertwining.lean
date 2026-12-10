module

public import LaguerreEvolution.Internal.JacobiEnsembleStationarity
import Mathlib.Tactic

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LaguerreGeneral.Internal

/-- Corollary 1.4 of arXiv:1609.03764v3, equation (9). The image of the upper
Jacobi ensemble under the Dixon–Anderson link is the lower Jacobi ensemble.
The parameter θ is β/2. -/
theorem jacobi_ensemble_intertwining (n : ℕ) (a b θ : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hθ : (1 / 2 : ℝ) ≤ θ) :
    dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hθ) ∘ₘ
      jacobiEnsembleMeasure (n + 1) (a - 1) (b - 1) θ = jacobiEnsembleMeasure n a b θ := by
  let L := dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hθ)
  let μ := jacobiEnsembleMeasure (n + 1) (a - 1) (b - 1) θ
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  have hb' : 0 < b - 1 := sub_pos.mpr hb
  have hθ0 : 0 < θ := by linarith
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_jacobiEnsembleMeasure (n + 1) (a - 1) (b - 1) θ ha' hb' hθ0
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  change L ∘ₘ μ = _
  apply jacobiEnsembleMeasure_unique_stationary n a b θ ha0 hb0 hθ (L ∘ₘ μ)
  intro T
  have hker := canonical_jacobi_kernel_intertwining n a b θ ha.le hb.le hθ T
  change L ∘ₖ canonicalJacobiTransitionKernel (n + 1) (a - 1) (b - 1) θ ha'.le hb'.le hθ T =
    canonicalJacobiTransitionKernel n a b θ ha0.le hb0.le hθ T ∘ₖ L at hker
  rw [Measure.comp_assoc, ← hker, ← Measure.comp_assoc]
  rw [show canonicalJacobiTransitionKernel (n + 1) (a - 1) (b - 1) θ ha'.le hb'.le hθ T ∘ₘ μ = μ from
    jacobiEnsembleMeasure_stationary (n + 1) (a - 1) (b - 1) θ ha' hb' hθ T]

end LaguerreGeneral.Internal
