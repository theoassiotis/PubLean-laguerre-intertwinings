module

public import LaguerreEvolution.Internal.JacobiEnsembleMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
namespace LaguerreGeneral.Internal

private theorem ae_no_collision (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂volume, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
  simp only [ae_all_iff]
  intro i j hij
  rw [ae_iff]
  simp only [not_not]
  let Li : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let Lj : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  let L := Li - Lj
  have hL : L.ker ≠ ⊤ := by
    intro h
    have hz : Pi.single i (1 : ℝ) ∈ L.ker := h ▸ Submodule.mem_top
    simp [L, Li, Lj, LinearMap.mem_ker, Pi.single_eq_of_ne hij.symm] at hz
  convert Measure.addHaar_submodule volume L.ker hL using 2
  ext x
  simp [L, Li, Lj, LinearMap.mem_ker, sub_eq_zero]

/-- All endpoint and coincidence faces of the weak chamber are Lebesgue null. -/
theorem jacobiEnsembleInterior_ae_eq_orderedUnitCube (n : ℕ) :
    jacobiEnsembleInterior n =ᵐ[(volume : Measure (Fin n → ℝ))] orderedUnitCube n := by
  have hB : (Set.pi Set.univ fun _ : Fin n => Ioo (0 : ℝ) 1) =ᵐ[
      (volume : Measure (Fin n → ℝ))] Icc (0 : Fin n → ℝ) 1 := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  filter_upwards [ae_no_collision n, hB] with x hdistinct hend
  apply propext
  refine ⟨fun hx => jacobiEnsembleInterior_subset_orderedUnitCube n hx, fun hx => ⟨?_, ?_⟩⟩
  · exact fun _ _ hij => lt_of_le_of_ne (hx.1 hij.le) (hdistinct _ _ hij.ne)
  · have h : x ∈ Set.pi Set.univ (fun _ : Fin n => Ioo (0 : ℝ) 1) := hend.mpr hx.2
    exact fun i => h i (mem_univ i)

theorem restrict_volume_jacobiEnsembleInterior_eq_orderedUnitCube (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (jacobiEnsembleInterior n) =
      volume.restrict (orderedUnitCube n) :=
  Measure.restrict_congr_set (jacobiEnsembleInterior_ae_eq_orderedUnitCube n)

theorem eq3_weight_in_beta (n : ℕ) (a b β : ℝ) (x : Fin n → ℝ) :
    jacobiEnsembleWeight n a b (β / 2) x =
      (∏ i, (x i) ^ (β / 2 * a - 1) * (1 - x i) ^ (β / 2 * b - 1)) *
      ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ β := by
  unfold jacobiEnsembleWeight
  rw [show 2 * (β / 2) = β by ring]

/-- Equation (3) with respect to ambient Lebesgue measure on the weak chamber. -/
theorem eq3_normalized_density_on_closedChamber (n : ℕ) (a b β : ℝ) :
    (jacobiEnsembleMeasure n a b (β / 2)).map
        (Subtype.val : orderedUnitCube n → Fin n → ℝ) =
      (jacobiEnsembleMass n a b (β / 2))⁻¹ •
        (volume.restrict (orderedUnitCube n)).withDensity (fun x => ENNReal.ofReal
          ((∏ i, (x i) ^ (β / 2 * a - 1) * (1 - x i) ^ (β / 2 * b - 1)) *
            ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ β)) := by
  rw [map_jacobiEnsembleMeasure_subtype_val, jacobiEnsembleUnnormalized,
    restrict_volume_jacobiEnsembleInterior_eq_orderedUnitCube]
  simp_rw [eq3_weight_in_beta]

theorem eq3_normalizing_constant_on_closedChamber (n : ℕ) (a b β : ℝ) :
    jacobiEnsembleMass n a b (β / 2) =
      ∫⁻ x in orderedUnitCube n, ENNReal.ofReal
        ((∏ i, (x i) ^ (β / 2 * a - 1) * (1 - x i) ^ (β / 2 * b - 1)) *
          ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ β) := by
  rw [jacobiEnsembleMass_eq_lintegral, restrict_volume_jacobiEnsembleInterior_eq_orderedUnitCube]
  simp_rw [eq3_weight_in_beta]

/-- The ambient measure for equation (3) is the normalized literal density
against Lebesgue measure restricted to the closed ordered chamber. -/
theorem map_jacobiEnsembleMeasure_eq_normalized_density (n : ℕ) (a b θ : ℝ) :
    (jacobiEnsembleMeasure n a b θ).map Subtype.val =
      (jacobiEnsembleMass n a b θ)⁻¹ •
        (volume.restrict (orderedUnitCube n)).withDensity
          (fun x => ENNReal.ofReal (jacobiEnsembleWeight n a b θ x)) := by
  rw [map_jacobiEnsembleMeasure_subtype_val, jacobiEnsembleUnnormalized,
    restrict_volume_jacobiEnsembleInterior_eq_orderedUnitCube]

end LaguerreGeneral.Internal
