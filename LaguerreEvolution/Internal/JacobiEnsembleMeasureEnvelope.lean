module

public import LaguerreEvolution.Internal.JacobiEnsembleWeight
public import LaguerreGeneral.Internal.SimplexBetaIntegral
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace LaguerreGeneral.Internal

/-- Tensor product of the one-coordinate endpoint factors, zero outside the open box. -/
noncomputable def jacobiEnsembleEndpointEnvelope (n : ℕ) (a b θ : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∏ i, (Ioo (0 : ℝ) 1).indicator
    (fun t => t ^ (θ * a - 1) * (1 - t) ^ (θ * b - 1)) (x i)

lemma jacobiEnsembleInterior_nonempty (n : ℕ) : (jacobiEnsembleInterior n).Nonempty := by
  refine ⟨fun i => ((i.val : ℝ) + 1) / ((n : ℝ) + 1), ?_, ?_⟩
  · intro i j hij
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℝ) + 1)).2
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hij)
    linarith only [hij']
  · intro i
    refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
    have hin : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
    linarith only [hin]

lemma measurable_jacobiEnsembleWeight (n : ℕ) (a b θ : ℝ) :
    Measurable (jacobiEnsembleWeight n a b θ) := by
  unfold jacobiEnsembleWeight
  fun_prop

lemma jacobiEnsembleWeight_pos {n : ℕ} (a b θ : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ jacobiEnsembleInterior n) : 0 < jacobiEnsembleWeight n a b θ x := by
  unfold jacobiEnsembleWeight
  apply mul_pos
  · refine Finset.prod_pos fun i _ => mul_pos ?_ ?_
    · exact Real.rpow_pos_of_pos (hx.2 i).1 _
    · exact Real.rpow_pos_of_pos (sub_pos.mpr (hx.2 i).2) _
  · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2
    exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (hx.1 hij)))) _

lemma jacobiEnsembleEndpointEnvelope_nonneg (n : ℕ) (a b θ : ℝ)
    (x : Fin n → ℝ) : 0 ≤ jacobiEnsembleEndpointEnvelope n a b θ x := by
  unfold jacobiEnsembleEndpointEnvelope
  refine Finset.prod_nonneg fun i _ => ?_
  by_cases hi : x i ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hi]
    exact mul_nonneg (Real.rpow_nonneg hi.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hi.2.le) _)
  · rw [indicator_of_notMem hi]

lemma jacobiEnsembleEndpointEnvelope_eq_prod_of_mem {n : ℕ} (a b θ : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n) :
    jacobiEnsembleEndpointEnvelope n a b θ x =
      ∏ i, (x i) ^ (θ * a - 1) * (1 - x i) ^ (θ * b - 1) := by
  unfold jacobiEnsembleEndpointEnvelope
  exact Finset.prod_congr rfl fun i _ => indicator_of_mem (hx.2 i) _

/-- On the chamber, the Vandermonde factor is at most one. -/
lemma jacobiEnsembleWeight_le_endpointEnvelope {n : ℕ} (a b θ : ℝ) (hθ : 0 ≤ θ)
    {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n) :
    jacobiEnsembleWeight n a b θ x ≤ jacobiEnsembleEndpointEnvelope n a b θ x := by
  unfold jacobiEnsembleWeight
  rw [jacobiEnsembleEndpointEnvelope_eq_prod_of_mem a b θ hx]
  apply mul_le_of_le_one_right
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hx.2 i).1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr (hx.2 i).2.le) _)
  · refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    · refine Finset.prod_le_one₀ (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (fun j hj => ?_)
      have hij := (Finset.mem_filter.mp hj).2
      rw [abs_of_pos (sub_pos.mpr (hx.1 hij))]
      apply Real.rpow_le_one (sub_nonneg.mpr (hx.1 hij).le)
      · linarith only [(hx.2 j).2, (hx.2 i).1]
      · positivity

/-- The endpoint envelope is integrable even when the endpoint powers are negative. -/
lemma integrable_jacobiEnsembleEndpointEnvelope (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    Integrable (jacobiEnsembleEndpointEnvelope n a b θ) := by
  unfold jacobiEnsembleEndpointEnvelope
  rw [volume_pi]
  apply Integrable.fin_nat_prod
  intro i
  rw [integrable_indicator_iff measurableSet_Ioo]
  let f : ℝ → ℝ := fun t => t ^ (θ * a - 1) * (1 - t) ^ (θ * b - 1)
  change Integrable f (volume.restrict (Ioo (0 : ℝ) 1))
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖f t‖ₑ = ENNReal.ofReal (f t) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg]
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [setLIntegral_congr_fun measurableSet_Ioo heq]
  exact (lintegral_beta_power (θ * a) (θ * b) (mul_pos hθ ha) (mul_pos hθ hb)).trans_lt
    ENNReal.ofReal_lt_top

lemma integrableOn_jacobiEnsembleWeight (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    IntegrableOn (jacobiEnsembleWeight n a b θ) (jacobiEnsembleInterior n) := by
  refine (integrable_jacobiEnsembleEndpointEnvelope n a b θ ha hb hθ).integrableOn.mono'
    (measurable_jacobiEnsembleWeight n a b θ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isOpen_jacobiEnsembleInterior n).measurableSet] with x hx
  rw [Real.norm_of_nonneg (jacobiEnsembleWeight_pos a b θ hx).le]
  exact jacobiEnsembleWeight_le_endpointEnvelope a b θ hθ.le hx

end LaguerreGeneral.Internal
