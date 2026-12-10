module

public import LaguerreEvolution.Internal.JacobiEnsembleBounds
public import LaguerreEvolution.Internal.JacobiEnsembleMeasureEnvelope
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory MvPolynomial
open scoped BigOperators
namespace LaguerreGeneral.Internal

lemma jacobiEnsembleWeight_mul_abs_drift_le {n : ℕ} (a b θ : ℝ)
    (hθ : (1/2 : ℝ) ≤ θ) {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n) (i : Fin n) :
    jacobiEnsembleWeight n a b θ x * |jacobiItoDrift n a b θ x i| ≤
      (2 * θ * (|a| + |a + b| + 2 * (n : ℝ))) * jacobiEnsembleEndpointEnvelope n a b θ x := by
  unfold jacobiEnsembleWeight
  rw [← jacobiEnsembleEndpointEnvelope_eq_prod_of_mem a b θ hx]
  have h0 := jacobiEnsembleEndpointEnvelope_nonneg n a b θ x
  have he : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ (2 * θ)) =
      jacobiEnsembleGapWeight n θ x := rfl
  rw [he, mul_assoc, mul_comm (2 * θ * _)]
  exact mul_le_mul_of_nonneg_left (jacobiEnsembleGapWeight_mul_abs_drift_le a b θ hθ hx i) h0

lemma jacobi_diffusion_half_le_two {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiEnsembleInterior n) (i : Fin n) : |2 * x i * (1 - x i)| ≤ 2 := by
  have hi0 := (hx.2 i).1.le
  have hi1 := (hx.2 i).2.le
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * x i) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith

lemma integrableOn_jacobiEnsembleWeightedRate_mul {n : ℕ} (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1/2 : ℝ) ≤ θ)
    (p q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    IntegrableOn (fun x => eval x q * jacobiEnsembleWeightedRate n a b θ p i x)
      (jacobiEnsembleInterior n) := by
  obtain ⟨C, hC⟩ := polynomial_bound_on_unitCube n q
  obtain ⟨D, hD⟩ := polynomial_bound_on_unitCube n (pderiv i (pderiv i p))
  obtain ⟨E, hE⟩ := polynomial_bound_on_unitCube n (pderiv i p)
  let B := 2 * θ * (|a| + |a + b| + 2 * (n : ℝ))
  have hθ0 : 0 < θ := by linarith
  refine ((integrable_jacobiEnsembleEndpointEnvelope n a b θ ha hb hθ0).const_mul
      (C * (2 * D + B * E))).integrableOn.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold jacobiEnsembleWeightedRate jacobiItoDrift
    exact q.continuous_eval.measurable.mul ((measurable_jacobiEnsembleWeight n a b θ).mul
      ((Measurable.mul (by fun_prop) (pderiv i (pderiv i p)).continuous_eval.measurable).add
        (Measurable.mul (by fun_prop) (pderiv i p).continuous_eval.measurable)))
  · filter_upwards [ae_restrict_mem (isOpen_jacobiEnsembleInterior n).measurableSet] with x hx
    have hx' := (jacobiEnsembleInterior_subset_orderedUnitCube n hx).2
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx')
    have hw0 := (jacobiEnsembleWeight_pos a b θ hx).le
    have hpos := jacobiEnsembleEndpointEnvelope_nonneg n a b θ x
    have hw := jacobiEnsembleWeight_le_endpointEnvelope a b θ hθ0.le hx
    have hwd := jacobiEnsembleWeight_mul_abs_drift_le a b θ hθ hx i
    let w := jacobiEnsembleWeight n a b θ x
    let V := jacobiEnsembleEndpointEnvelope n a b θ x
    let z := 2 * x i * (1 - x i)
    let p₂ := eval x (pderiv i (pderiv i p))
    let p₁ := eval x (pderiv i p)
    let d := jacobiItoDrift n a b θ x i
    have hfirst : (w * |z|) * |p₂| ≤ (V * 2) * D :=
      mul_le_mul (mul_le_mul hw (jacobi_diffusion_half_le_two hx i) (abs_nonneg _) hpos)
        (hD x hx') (abs_nonneg _) (by positivity)
    have hsecond : (w * |d|) * |p₁| ≤ (B * V) * E :=
      mul_le_mul hwd (hE x hx') (abs_nonneg _) (by dsimp [B, V]; positivity)
    change |eval x q * (w * (z * p₂ + d * p₁))| ≤ C * (2 * D + B * E) * V
    rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    calc
      _ ≤ C * (w * (|z * p₂| + |d * p₁|)) := by
        apply mul_le_mul (hC x hx') (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw0)
        · positivity
        · exact hC0
      _ = C * ((w * |z|) * |p₂| + (w * |d|) * |p₁|) := by simp only [abs_mul]; ring
      _ ≤ C * ((V * 2) * D + (B * V) * E) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC0
      _ = _ := by ring

lemma integrableOn_jacobiEnsembleFlux_mul {n : ℕ} (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    (p q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    IntegrableOn (fun x => eval x q * jacobiEnsembleFlux n a b θ p i x)
      (jacobiEnsembleInterior n) := by
  let r := q * (2 : MvPolynomial (Fin n) ℝ) * X i * (1 - X i) * pderiv i p
  obtain ⟨C, hC⟩ := polynomial_bound_on_unitCube n r
  refine ((integrableOn_jacobiEnsembleWeight n a b θ ha hb hθ).const_mul C).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold jacobiEnsembleFlux
    exact q.continuous_eval.measurable.mul ((Measurable.mul (by fun_prop)
      (measurable_jacobiEnsembleWeight n a b θ)).mul (pderiv i p).continuous_eval.measurable)
  · filter_upwards [ae_restrict_mem (isOpen_jacobiEnsembleInterior n).measurableSet] with x hx
    have hw0 := (jacobiEnsembleWeight_pos a b θ hx).le
    have hr : eval x q * jacobiEnsembleFlux n a b θ p i x =
        jacobiEnsembleWeight n a b θ x * eval x r := by
      unfold jacobiEnsembleFlux
      simp [r, map_mul, map_sub]
      ring
    rw [hr, norm_mul, Real.norm_of_nonneg hw0, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x (jacobiEnsembleInterior_subset_orderedUnitCube n hx).2) hw0

end LaguerreGeneral.Internal
