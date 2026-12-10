module

public import LaguerreEvolution.Internal.JacobiEnsembleWeight
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory MvPolynomial
open scoped BigOperators
namespace LaguerreGeneral.Internal

noncomputable def jacobiEnsembleGapWeight (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ (2 * θ)

lemma jacobi_gap_abs_le_one {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n)
    (i j : Fin n) : |x i - x j| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [(hx.2 i).1, (hx.2 j).2], by linarith [(hx.2 i).2, (hx.2 j).1]⟩

private lemma jacobi_gap_power_le_one {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiEnsembleInterior n) {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin n) :
    |x j - x i| ^ (2 * θ) ≤ 1 :=
  Real.rpow_le_one (abs_nonneg _) (jacobi_gap_abs_le_one hx j i) (by positivity)

lemma jacobiEnsembleGapWeight_nonneg (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    0 ≤ jacobiEnsembleGapWeight n θ x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

lemma jacobiEnsembleGapWeight_le_one {n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n) :
    jacobiEnsembleGapWeight n θ x ≤ 1 := by
  unfold jacobiEnsembleGapWeight
  apply Finset.prod_le_one₀
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  · exact fun i _ => Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun j _ => jacobi_gap_power_le_one hx hθ i j)

private lemma prod_le_selected_of_small {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ j ∈ s, 0 ≤ f j) (h1 : ∀ j ∈ s, f j ≤ 1) {i : ι} (hi : i ∈ s) :
    ∏ j ∈ s, f j ≤ f i := by
  classical
  rw [← Finset.prod_erase_mul _ _ hi]
  exact mul_le_of_le_one_left (h0 i hi) (Finset.prod_le_one₀
    (fun j hj => h0 j (Finset.mem_of_mem_erase hj)) (fun j hj => h1 j (Finset.mem_of_mem_erase hj)))

/-- At β ≥ 1 the gap weight absorbs any single collision pole. -/
lemma jacobiEnsembleGapWeight_le_gap {n : ℕ} {θ : ℝ} (hθ : (1/2 : ℝ) ≤ θ)
    {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n) {i j : Fin n} (hij : i ≠ j) :
    jacobiEnsembleGapWeight n θ x ≤ |x i - x j| := by
  classical
  have h0 : 0 ≤ θ := by linarith
  have h (i j : Fin n) (hij : i < j) : jacobiEnsembleGapWeight n θ x ≤ |x j - x i| := by
    unfold jacobiEnsembleGapWeight
    calc
      _ ≤ ∏ l ∈ Finset.univ.filter (fun l => i < l), |x l - x i| ^ (2 * θ) := by
        apply prod_le_selected_of_small _ _ (Finset.mem_univ i)
        · exact fun _ _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
        · exact fun k _ => Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
            (fun l _ => jacobi_gap_power_le_one hx h0 k l)
      _ ≤ |x j - x i| ^ (2 * θ) :=
        prod_le_selected_of_small (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
          (fun l _ => jacobi_gap_power_le_one hx h0 i l) (by simp [hij])
      _ ≤ _ := Real.rpow_le_self_of_le_one (abs_nonneg _) (jacobi_gap_abs_le_one hx j i) (by linarith)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [abs_sub_comm]
    exact h i j hlt
  · exact h j i hgt

lemma jacobiEnsembleGapWeight_mul_abs_drift_le {n : ℕ} (a b θ : ℝ)
    (hθ : (1/2 : ℝ) ≤ θ) {x : Fin n → ℝ} (hx : x ∈ jacobiEnsembleInterior n) (i : Fin n) :
    jacobiEnsembleGapWeight n θ x * |jacobiItoDrift n a b θ x i| ≤
      2 * θ * (|a| + |a + b| + 2 * (n : ℝ)) := by
  classical
  have hθ0 : 0 ≤ θ := by linarith
  let w := jacobiEnsembleGapWeight n θ x
  have hw0 : 0 ≤ w := jacobiEnsembleGapWeight_nonneg n θ x
  have hw1 : w ≤ 1 := jacobiEnsembleGapWeight_le_one hθ0 hx
  have hi0 : 0 ≤ x i := (hx.2 i).1.le
  have hi1 : x i ≤ 1 := (hx.2 i).2.le
  have hv0 : 0 ≤ 2 * x i * (1 - x i) := by positivity
  have hv2 : 2 * x i * (1 - x i) ≤ 2 := by
    calc
      _ ≤ (2 * x i) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith
  have hsingle (j : Fin n) (hji : j ≠ i) : w * |2 * x i * (1 - x i) / (x i - x j)| ≤ 2 := by
    have hg : 0 < |x i - x j| := abs_pos.mpr (sub_ne_zero.mpr (fun he => hji (hx.1.injective he).symm))
    rw [abs_div, abs_of_nonneg hv0, ← mul_div_assoc]
    apply (div_le_iff₀ hg).2
    calc
      w * (2 * x i * (1 - x i)) ≤ |x i - x j| * 2 :=
        mul_le_mul (jacobiEnsembleGapWeight_le_gap hθ hx hji.symm) hv2 hv0 (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hsum : w * |∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)| ≤ 2 * (n : ℝ) := by
    calc
      _ ≤ w * ∑ j ∈ Finset.univ.erase i, |2 * x i * (1 - x i) / (x i - x j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw0
      _ ≤ (∑ _j ∈ Finset.univ.erase i, (2 : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hsingle j (Finset.mem_erase.mp hj).1
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hn := Finset.card_le_univ (Finset.univ.erase i)
        simp only [Fintype.card_fin] at hn
        have hh : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
  have hab : |a - (a + b) * x i| ≤ |a| + |a + b| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hi0]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) hi1
  unfold jacobiItoDrift
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * θ)]
  rw [mul_left_comm w]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ w * (|a - (a + b) * x i| + |∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hw0
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans hab) hsum

end LaguerreGeneral.Internal
