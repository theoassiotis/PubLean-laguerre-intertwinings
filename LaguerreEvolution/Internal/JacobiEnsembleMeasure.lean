module

public import LaguerreEvolution.Internal.JacobiEnsembleMeasureEnvelope
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- The unnormalized measure with the density in equation (3) on the open chamber. -/
noncomputable def jacobiEnsembleUnnormalized (n : ℕ) (a b θ : ℝ) : Measure (Fin n → ℝ) :=
  (volume.restrict (jacobiEnsembleInterior n)).withDensity
    (fun x => ENNReal.ofReal (jacobiEnsembleWeight n a b θ x))

/-- Total mass of the unnormalized Jacobi density. -/
noncomputable def jacobiEnsembleMass (n : ℕ) (a b θ : ℝ) : ℝ≥0∞ :=
  jacobiEnsembleUnnormalized n a b θ univ

/-- The probability law of equation (3), realized on the closed ordered cube. -/
noncomputable def jacobiEnsembleMeasure (n : ℕ) (a b θ : ℝ) : Measure (orderedUnitCube n) :=
  (jacobiEnsembleMass n a b θ)⁻¹ • (jacobiEnsembleUnnormalized n a b θ).comap Subtype.val

lemma jacobiEnsembleUnnormalized_apply (n : ℕ) (a b θ : ℝ)
    {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) :
    jacobiEnsembleUnnormalized n a b θ U =
      ∫⁻ x in U ∩ jacobiEnsembleInterior n, ENNReal.ofReal (jacobiEnsembleWeight n a b θ x) := by
  rw [jacobiEnsembleUnnormalized, withDensity_apply _ hU, Measure.restrict_restrict hU]

lemma jacobiEnsembleMass_eq_lintegral (n : ℕ) (a b θ : ℝ) :
    jacobiEnsembleMass n a b θ =
      ∫⁻ x in jacobiEnsembleInterior n, ENNReal.ofReal (jacobiEnsembleWeight n a b θ x) := by
  rw [jacobiEnsembleMass, jacobiEnsembleUnnormalized_apply n a b θ MeasurableSet.univ, univ_inter]

lemma jacobiEnsembleMass_toReal (n : ℕ) (a b θ : ℝ) :
    (jacobiEnsembleMass n a b θ).toReal =
      ∫ x in jacobiEnsembleInterior n, jacobiEnsembleWeight n a b θ x := by
  rw [jacobiEnsembleMass_eq_lintegral]
  symm
  apply integral_eq_lintegral_of_nonneg_ae ?_
    (measurable_jacobiEnsembleWeight n a b θ).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (isOpen_jacobiEnsembleInterior n).measurableSet] with x hx
  exact (jacobiEnsembleWeight_pos a b θ hx).le

lemma jacobiEnsembleUnnormalized_pos (n : ℕ) (a b θ : ℝ)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hne : (U ∩ jacobiEnsembleInterior n).Nonempty) :
    0 < jacobiEnsembleUnnormalized n a b θ U := by
  rw [jacobiEnsembleUnnormalized_apply n a b θ hU.measurableSet,
    setLIntegral_pos_iff (measurable_jacobiEnsembleWeight n a b θ).ennreal_ofReal]
  refine lt_of_lt_of_le
    ((hU.inter (isOpen_jacobiEnsembleInterior n)).measure_pos volume hne) (measure_mono ?_)
  intro x hx
  exact ⟨(ENNReal.ofReal_pos.mpr (jacobiEnsembleWeight_pos a b θ hx.2)).ne', hx⟩

lemma jacobiEnsembleMass_pos (n : ℕ) (a b θ : ℝ) : 0 < jacobiEnsembleMass n a b θ := by
  exact jacobiEnsembleUnnormalized_pos n a b θ isOpen_univ
    (by simpa only [univ_inter] using jacobiEnsembleInterior_nonempty n)

lemma jacobiEnsembleMass_lt_top (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) : jacobiEnsembleMass n a b θ < ∞ := by
  rw [jacobiEnsembleMass_eq_lintegral]
  have h := (integrableOn_jacobiEnsembleWeight n a b θ ha hb hθ).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at h
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

lemma jacobiEnsembleMass_toReal_pos (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) : 0 < (jacobiEnsembleMass n a b θ).toReal :=
  ENNReal.toReal_pos (jacobiEnsembleMass_pos n a b θ).ne'
    (jacobiEnsembleMass_lt_top n a b θ ha hb hθ).ne

lemma jacobiEnsembleUnnormalized_ae_mem_interior (n : ℕ) (a b θ : ℝ) :
    ∀ᵐ x ∂jacobiEnsembleUnnormalized n a b θ, x ∈ jacobiEnsembleInterior n :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_jacobiEnsembleInterior n).measurableSet)

lemma jacobiEnsembleUnnormalized_restrict_orderedUnitCube (n : ℕ) (a b θ : ℝ) :
    (jacobiEnsembleUnnormalized n a b θ).restrict (orderedUnitCube n) =
      jacobiEnsembleUnnormalized n a b θ := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [jacobiEnsembleUnnormalized_ae_mem_interior n a b θ] with x hx
  exact jacobiEnsembleInterior_subset_orderedUnitCube n hx

lemma jacobiEnsembleMeasure_apply (n : ℕ) (a b θ : ℝ)
    {U : Set (orderedUnitCube n)} (hU : MeasurableSet U) :
    jacobiEnsembleMeasure n a b θ U =
      (jacobiEnsembleMass n a b θ)⁻¹ * jacobiEnsembleUnnormalized n a b θ (Subtype.val '' U) := by
  have h := MeasurableEmbedding.subtype_coe (isClosed_orderedUnitCube n).measurableSet
  rw [jacobiEnsembleMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.comap_apply _ h.injective (fun _ s => h.measurableSet_image.mpr s) _ hU]

lemma map_jacobiEnsembleMeasure_subtype_val (n : ℕ) (a b θ : ℝ) :
    (jacobiEnsembleMeasure n a b θ).map (Subtype.val : orderedUnitCube n → Fin n → ℝ) =
      (jacobiEnsembleMass n a b θ)⁻¹ • jacobiEnsembleUnnormalized n a b θ := by
  rw [jacobiEnsembleMeasure, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    map_comap_subtype_coe (isClosed_orderedUnitCube n).measurableSet,
    jacobiEnsembleUnnormalized_restrict_orderedUnitCube]

lemma jacobiEnsembleMeasure_ae_mem_interior (n : ℕ) (a b θ : ℝ) :
    ∀ᵐ x ∂jacobiEnsembleMeasure n a b θ, x.val ∈ jacobiEnsembleInterior n := by
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isOpen_jacobiEnsembleInterior n).measurableSet).mp
  rw [map_jacobiEnsembleMeasure_subtype_val]
  exact Measure.ae_smul_measure (jacobiEnsembleUnnormalized_ae_mem_interior n a b θ) _

lemma isProbabilityMeasure_jacobiEnsembleMeasure (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) : IsProbabilityMeasure (jacobiEnsembleMeasure n a b θ) := by
  constructor
  rw [jacobiEnsembleMeasure_apply n a b θ MeasurableSet.univ, image_univ, Subtype.range_coe,
    ← Measure.restrict_apply_univ, jacobiEnsembleUnnormalized_restrict_orderedUnitCube]
  exact ENNReal.inv_mul_cancel (jacobiEnsembleMass_pos n a b θ).ne'
    (jacobiEnsembleMass_lt_top n a b θ ha hb hθ).ne

/-- Integration of an ambient real test against the normalized chamber law. -/
lemma integral_jacobiEnsembleMeasure (n : ℕ) (a b θ : ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ x, f x.val ∂jacobiEnsembleMeasure n a b θ) =
      (jacobiEnsembleMass n a b θ).toReal⁻¹ *
        ∫ x in jacobiEnsembleInterior n, jacobiEnsembleWeight n a b θ x * f x := by
  rw [jacobiEnsembleMeasure, integral_smul_measure, ENNReal.toReal_inv,
    integral_subtype_comap (isClosed_orderedUnitCube n).measurableSet f,
    jacobiEnsembleUnnormalized_restrict_orderedUnitCube, jacobiEnsembleUnnormalized,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_jacobiEnsembleWeight n a b θ).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_jacobiEnsembleInterior n).measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (jacobiEnsembleWeight_pos a b θ hx).le]

/-- Every relatively open neighborhood of a strict interior point has positive mass. -/
lemma jacobiEnsembleMeasure_pos_of_isOpen (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    {U : Set (orderedUnitCube n)} (hU : IsOpen U) {x : orderedUnitCube n}
    (hxU : x ∈ U) (hx : x.val ∈ jacobiEnsembleInterior n) :
    0 < jacobiEnsembleMeasure n a b θ U := by
  rw [jacobiEnsembleMeasure_apply n a b θ hU.measurableSet]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  have heq : jacobiEnsembleUnnormalized n a b θ (V ∩ orderedUnitCube n) =
      jacobiEnsembleUnnormalized n a b θ V := by
    rw [← Measure.restrict_apply hV.measurableSet, jacobiEnsembleUnnormalized_restrict_orderedUnitCube]
  rw [heq]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.inv_ne_zero.mpr (jacobiEnsembleMass_lt_top n a b θ ha hb hθ).ne)
    (jacobiEnsembleUnnormalized_pos n a b θ hV ⟨x.val, hxU, hx⟩).ne')

lemma jacobiEnsembleInterior_subset_support_jacobiEnsembleMeasure (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    {x : orderedUnitCube n} (hx : x.val ∈ jacobiEnsembleInterior n) :
    x ∈ (jacobiEnsembleMeasure n a b θ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  exact lt_of_lt_of_le (jacobiEnsembleMeasure_pos_of_isOpen n a b θ ha hb hθ hV hxV hx)
    (measure_mono hVU)

/-- A continuous nonnegative test with zero Jacobi mean vanishes at each strict
interior point. -/
lemma eq_zero_of_integral_jacobiEnsembleMeasure_eq_zero (n : ℕ) (a b θ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) {f : orderedUnitCube n → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hzero : (∫ x, f x ∂jacobiEnsembleMeasure n a b θ) = 0)
    {x : orderedUnitCube n} (hx : x.val ∈ jacobiEnsembleInterior n) : f x = 0 := by
  by_contra hne
  let := isProbabilityMeasure_jacobiEnsembleMeasure n a b θ ha hb hθ
  have hfi : Integrable f (jacobiEnsembleMeasure n a b θ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hpos := (integral_pos_iff_support_of_nonneg hf0 hfi).2
    (jacobiEnsembleMeasure_pos_of_isOpen n a b θ ha hb hθ hf.isOpen_support hne hx)
  exact hpos.ne' hzero

end LaguerreGeneral.Internal
