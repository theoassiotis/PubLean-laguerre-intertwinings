module

public import LaguerreEvolution.Internal.JacobiEnsembleIntegrability
public import LaguerreEvolution.Internal.JacobiEnsembleFlux
public import LaguerreEvolution.Internal.JacobiEnsembleSlicing
public import LaguerreEvolution.Internal.JacobiEnsembleMeasure
public import LaguerreEvolution.Internal.JacobiPolynomialConstants
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory MvPolynomial
open scoped BigOperators
namespace LaguerreGeneral.Internal

/-- The bilinear energy density for the Jacobi generator. -/
noncomputable def jacobiPolynomialEnergy (n : ℕ) (p q : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, 2 * x i * (1 - x i) * eval x (pderiv i p) * eval x (pderiv i q)

lemma continuous_jacobiPolynomialEnergy (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    Continuous (jacobiPolynomialEnergy n p q) := by
  unfold jacobiPolynomialEnergy
  exact continuous_finsetSum _ fun i _ =>
    ((show Continuous (fun x : Fin n → ℝ => 2 * x i * (1 - x i)) from by fun_prop).mul
      (pderiv i p).continuous_eval).mul (pderiv i q).continuous_eval

lemma jacobiPolynomialEnergy_self_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Icc (0 : Fin n → ℝ) 1) : 0 ≤ jacobiPolynomialEnergy n p p x := by
  apply Finset.sum_nonneg
  intro i _
  rw [mul_assoc, ← sq]
  have hi₀ := hx.1 i
  have hi₁ := hx.2 i
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hi₀) (sub_nonneg.mpr hi₁)) (sq_nonneg _)

private lemma setIntegral_jacobiEnsemble_coordinate_product {n : ℕ} (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (p q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (∫ x in jacobiEnsembleInterior n, (eval x p * jacobiEnsembleWeightedRate n a b θ q i x +
        eval x (pderiv i p) * jacobiEnsembleFlux n a b θ q i x)) = 0 := by
  let F := fun x : Fin n → ℝ => eval x p * jacobiEnsembleFlux n a b θ q i x
  have hθ0 : 0 < θ := by linarith
  apply setIntegral_jacobiEnsembleInterior_eq_zero_of_hasDerivAt i (F := F)
  · exact (integrableOn_jacobiEnsembleWeightedRate_mul a b θ ha hb hθ q p i).add
      (integrableOn_jacobiEnsembleFlux_mul a b θ ha hb hθ0 q (pderiv i p) i)
  · intro x hx
    have hu : Function.update x i (x i) ∈ jacobiEnsembleInterior n := by simpa using hx
    have hd := (hasDerivAt_polynomial_update n p x i (x i)).fun_mul
      (hasDerivAt_jacobiEnsembleFlux n a b θ q i x (x i) hu)
    simpa only [F, Function.update_eq_self, add_comm] using hd
  · intro x _
    have hu : Continuous (fun t : ℝ => Function.update x i t) :=
      (continuous_update (A := fun _ : Fin n => ℝ) i).comp
        (continuous_const.prodMk (continuous_id : Continuous (fun t : ℝ => t)))
    exact ((p.continuous_eval.comp hu).mul
      (continuous_jacobiEnsembleFlux_update n a b θ q i x (mul_pos hθ0 ha) (mul_pos hθ0 hb) hθ0)).continuousOn
  · intro x hx t ht ht'
    simp only [F, jacobiEnsembleFlux_update_eq_zero_on_boundary n a b θ q i x hθ0 hx t ht ht', mul_zero]

private lemma sum_jacobiEnsembleWeightedRate {n k : ℕ} (a b θ : ℝ)
    (q : symmetricDegreeSubmodule n k) {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n) :
    (∑ i, jacobiEnsembleWeightedRate n a b θ q.val i x) =
      jacobiEnsembleWeight n a b θ x * eval x (jacobiDegreeLinearMap n k a b θ q).val := by
  classical
  change _ = _ * eval x (jacobiPolynomialRepresentative n a b θ q.val
    ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1)
  rw [← (jacobiPolynomialRepresentative_spec n a b θ q.val
    ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1).2.2 x hx.1.injective]
  simp only [jacobiEnsembleWeightedRate, jacobiGeneratorExpr, jacobiItoDrift,
    partialExpr_polynomial_eval, partialExpr_partialExpr_polynomial_eval]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For equation (3), the actual polynomial generator and its bilinear energy
are related by integration by parts, including β = 1. -/
theorem jacobiEnsemble_integral_generator_mul {n k : ℕ} (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (p : MvPolynomial (Fin n) ℝ) (q : symmetricDegreeSubmodule n k) :
    (∫ x, eval x.val p * eval x.val (jacobiDegreeLinearMap n k a b θ q).val
        ∂jacobiEnsembleMeasure n a b θ) =
      -(∫ x, jacobiPolynomialEnergy n p q.val x.val ∂jacobiEnsembleMeasure n a b θ) := by
  classical
  have hθ0 : 0 < θ := by linarith
  let w := jacobiEnsembleWeight n a b θ
  let A := jacobiDegreeLinearMap n k a b θ
  let S := jacobiEnsembleInterior n
  let G := fun (i : Fin n) (x : Fin n → ℝ) =>
    eval x p * jacobiEnsembleWeightedRate n a b θ q.val i x +
      eval x (pderiv i p) * jacobiEnsembleFlux n a b θ q.val i x
  have hG (i : Fin n) : IntegrableOn (G i) S :=
    (integrableOn_jacobiEnsembleWeightedRate_mul a b θ ha hb hθ q.val p i).add
      (integrableOn_jacobiEnsembleFlux_mul a b θ ha hb hθ0 q.val (pderiv i p) i)
  have hGL : (∫ x in S, ∑ i, G i x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hG i)]
    exact Finset.sum_eq_zero fun i _ => setIntegral_jacobiEnsemble_coordinate_product a b θ ha hb hθ p q.val i
  have hl (x : Fin n → ℝ) (hx : x ∈ S) :
      (∑ i, G i x) = w x * (eval x p * eval x (A q).val) + w x * jacobiPolynomialEnergy n p q.val x := by
    simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_jacobiEnsembleWeightedRate a b θ q hx]
    have h : (∑ i, eval x (pderiv i p) * jacobiEnsembleFlux n a b θ q.val i x) =
        w x * jacobiPolynomialEnergy n p q.val x := by
      simp only [jacobiPolynomialEnergy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w, jacobiEnsembleFlux]
      ring
    rw [h]
    dsimp only [w, A]
    ring
  have hlInt : IntegrableOn (fun x => w x * (eval x p * eval x (A q).val)) S := by
    refine (integrable_finsetSum Finset.univ fun i _ =>
      integrableOn_jacobiEnsembleWeightedRate_mul a b θ ha hb hθ q.val p i).congr ?_
    filter_upwards [ae_restrict_mem (isOpen_jacobiEnsembleInterior n).measurableSet] with x hx
    simp only [← Finset.mul_sum, sum_jacobiEnsembleWeightedRate a b θ q hx]
    dsimp only [w, A]
    ring
  have hrInt : IntegrableOn (fun x => w x * jacobiPolynomialEnergy n p q.val x) S := by
    refine (integrable_finsetSum Finset.univ fun i _ =>
      integrableOn_jacobiEnsembleFlux_mul a b θ ha hb hθ0 q.val (pderiv i p) i).congr ?_
    apply Filter.Eventually.of_forall
    intro x
    simp only [jacobiPolynomialEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w, jacobiEnsembleFlux]
    ring
  have hsumzero : ((∫ x in S, w x * (eval x p * eval x (A q).val)) +
      ∫ x in S, w x * jacobiPolynomialEnergy n p q.val x) = 0 := by
    rw [← integral_add hlInt hrInt]
    exact (setIntegral_congr_fun (isOpen_jacobiEnsembleInterior n).measurableSet
      (fun x hx => (hl x hx).symm)).trans hGL
  change (∫ x, (fun y => eval y p * eval y (A q).val) x.val ∂jacobiEnsembleMeasure n a b θ) =
    -(∫ x, jacobiPolynomialEnergy n p q.val x.val ∂jacobiEnsembleMeasure n a b θ)
  rw [integral_jacobiEnsembleMeasure n a b θ (fun y => eval y p * eval y (A q).val),
    integral_jacobiEnsembleMeasure n a b θ (jacobiPolynomialEnergy n p q.val)]
  rw [show (∫ x in S, w x * (eval x p * eval x (A q).val)) =
    -(∫ x in S, w x * jacobiPolynomialEnergy n p q.val x) by linarith only [hsumzero], mul_neg]

end LaguerreGeneral.Internal
