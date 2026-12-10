module

public import LaguerreEvolution.Internal.JacobiEnsembleIntegrationByParts
public import LaguerreEvolution.Internal.JacobiPolynomialStationarity
public import LaguerreEvolution.Internal.CanonicalSourceKernels
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory ProbabilityTheory MvPolynomial
open scoped NNReal BigOperators
namespace LaguerreGeneral.Internal

/-- The actual Jacobi generator on symmetric polynomials has only constants
in its kernel, by the weighted energy identity. -/
theorem jacobiDegreeLinearMap_eq_zero_implies_constant {n k : ℕ} (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (p : symmetricDegreeSubmodule n k) (h : jacobiDegreeLinearMap n k a b θ p = 0) :
    ∃ c : ℝ, p.val = MvPolynomial.C c := by
  have hθ0 : 0 < θ := by linarith
  have henergy := jacobiEnsemble_integral_generator_mul a b θ ha hb hθ p.val p
  rw [h] at henergy
  simp only [Submodule.coe_zero, map_zero, mul_zero, integral_zero, zero_eq_neg] at henergy
  have he : ∀ x ∈ jacobiEnsembleInterior n, jacobiPolynomialEnergy n p.val p.val x = 0 := by
    intro x hx
    let z : orderedUnitCube n := ⟨x, jacobiEnsembleInterior_subset_orderedUnitCube n hx⟩
    exact eq_zero_of_integral_jacobiEnsembleMeasure_eq_zero n a b θ ha hb hθ0
      ((continuous_jacobiPolynomialEnergy n p.val p.val).comp continuous_subtype_val)
      (fun y => jacobiPolynomialEnergy_self_nonneg p.val y.property.2) henergy (x := z) hx
  refine ⟨p.val.coeff 0, polynomial_eq_C_of_pderiv_eq_zero p.val ?_⟩
  intro i
  apply polynomial_eq_zero_of_eval_eq_zero_on_jacobiInterior
  intro x hx
  have hs (j : Fin n) : 0 ≤ 2 * x j * (1 - x j) * eval x (pderiv j p.val) * eval x (pderiv j p.val) := by
    rw [mul_assoc, ← sq]
    have hj₀ := (hx.2 j).1
    have hj₁ := (hx.2 j).2
    positivity
  have hle : 2 * x i * (1 - x i) * eval x (pderiv i p.val) * eval x (pderiv i p.val) ≤
      jacobiPolynomialEnergy n p.val p.val x :=
    Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
  have hz := le_antisymm (hle.trans_eq (he x hx)) (hs i)
  have hcoef : 0 < 2 * x i * (1 - x i) := by
    have hi₀ := (hx.2 i).1
    have hi₁ := (hx.2 i).2
    positivity
  rw [mul_assoc, ← sq, mul_eq_zero, or_iff_right hcoef.ne', sq_eq_zero_iff] at hz
  exact hz

/-- The probability density in equation (3) is stationary for the actual
Jacobi kernel, for every positive (a,b) and β ≥ 1. -/
theorem jacobiEnsembleMeasure_stationary (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ) (T : ℝ≥0) :
    canonicalJacobiTransitionKernel n a b θ ha.le hb.le hθ T ∘ₘ jacobiEnsembleMeasure n a b θ =
      jacobiEnsembleMeasure n a b θ := by
  have hθ0 : 0 < θ := by linarith
  let := isProbabilityMeasure_jacobiEnsembleMeasure n a b θ ha hb hθ0
  apply (jacobiSourceTransitionKernel_stationary_iff (faithfulFilteredBrownianBasis n)
    a b θ ha.le hb.le hθ (jacobiEnsembleMeasure n a b θ)).2 _ T
  intro k p
  simpa [jacobiPolynomialEnergy] using
    jacobiEnsemble_integral_generator_mul a b θ ha hb hθ (1 : MvPolynomial (Fin n) ℝ) p

/-- Equation (3) is the unique stationary probability law on the weak ordered cube. -/
theorem jacobiEnsembleMeasure_unique_stationary (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (μ : Measure (orderedUnitCube n)) [IsProbabilityMeasure μ]
    (hμ : ∀ T : ℝ≥0, canonicalJacobiTransitionKernel n a b θ ha.le hb.le hθ T ∘ₘ μ = μ) :
    μ = jacobiEnsembleMeasure n a b θ := by
  have hθ0 : 0 < θ := by linarith
  let := isProbabilityMeasure_jacobiEnsembleMeasure n a b θ ha hb hθ0
  exact jacobiSourceTransitionKernel_stationary_unique (faithfulFilteredBrownianBasis n)
    a b θ ha.le hb.le hθ μ (jacobiEnsembleMeasure n a b θ)
    (fun _ p h => jacobiDegreeLinearMap_eq_zero_implies_constant a b θ ha hb hθ p h) hμ
    (jacobiEnsembleMeasure_stationary n a b θ ha hb hθ)

end LaguerreGeneral.Internal
