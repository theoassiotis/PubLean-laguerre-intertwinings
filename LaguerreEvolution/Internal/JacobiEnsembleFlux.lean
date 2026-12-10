module

public import LaguerreEvolution.Internal.JacobiEnsembleWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

@[expose] public section

open Set MvPolynomial
open scoped BigOperators

namespace LaguerreGeneral.Internal

private noncomputable def jacobiEnsembleGapWeight (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ k, ∏ j ∈ Finset.univ.filter (fun j => k < j), |x j - x k| ^ (2 * θ)

private lemma hasDerivAt_prod_relative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ) (t : ℝ)
    (h : ∀ j ∈ s, HasDerivAt (f j) (f j t * g j) t) :
    HasDerivAt (fun u => ∏ j ∈ s, f j u) ((∏ j ∈ s, f j t) * ∑ j ∈ s, g j) t := by
  rw [Finset.mul_sum]
  convert HasDerivAt.fun_finsetProd h using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul _ _ hj]

private lemma hasDerivAt_jacobiEnsemble_gapFactor {n : ℕ} (x : Fin n → ℝ)
    (i k j : Fin n) (θ t : ℝ) (hgap : Function.update x i t k < Function.update x i t j) :
    HasDerivAt (fun s => |Function.update x i s j - Function.update x i s k| ^ (2 * θ))
      (|Function.update x i t j - Function.update x i t k| ^ (2 * θ) *
        (((if j = i then 1 else 0) - (if k = i then 1 else 0)) *
          (2 * θ) / (Function.update x i t j - Function.update x i t k))) t := by
  have hcoord (l : Fin n) :
      HasDerivAt (fun s => Function.update x i s l) (if l = i then (1 : ℝ) else 0) t := by
    rcases eq_or_ne l i with rfl | hne
    · simpa only [Function.update_self, ite_true, eq_self] using hasDerivAt_id' t
    · simpa only [Function.update_of_ne hne, ite_eq_right hne] using hasDerivAt_const t (x l)
  have hd := (hcoord j).fun_sub (hcoord k)
  have hpos := sub_pos.mpr hgap
  have habs := (hasDerivAt_abs_pos hpos).comp t hd
  simp only [Function.comp_def, one_mul] at habs
  have hpow := habs.rpow_const (p := 2 * θ) (Or.inl (abs_pos.mpr hpos.ne').ne')
  convert hpow using 1
  rw [abs_of_pos hpos, Real.rpow_sub_one hpos.ne']
  ring

private lemma hasDerivAt_jacobiEnsembleGapWeight {n : ℕ} (θ : ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ)
    (ht : StrictMono (Function.update x i t)) :
    HasDerivAt (fun s => jacobiEnsembleGapWeight n θ (Function.update x i s))
      (jacobiEnsembleGapWeight n θ (Function.update x i t) *
        ∑ j ∈ Finset.univ.erase i, (2 * θ) / (Function.update x i t i - Function.update x i t j)) t := by
  let z := Function.update x i t
  let g : Fin n → ℝ := fun j => (2 * θ) / (z i - z j)
  let row : Fin n → ℝ := fun k =>
    if k = i then ∑ j ∈ Finset.univ.filter (fun j => i < j), g j
    else if k < i then g k else 0
  have hrow (k : Fin n) :
      HasDerivAt (fun s => ∏ j ∈ Finset.univ.filter (fun j => k < j),
        |Function.update x i s j - Function.update x i s k| ^ (2 * θ))
        ((∏ j ∈ Finset.univ.filter (fun j => k < j), |z j - z k| ^ (2 * θ)) * row k) t := by
    have hf := hasDerivAt_prod_relative (Finset.univ.filter (fun j => k < j))
      (fun j s => |Function.update x i s j - Function.update x i s k| ^ (2 * θ))
      (fun j => ((if j = i then 1 else 0) - (if k = i then 1 else 0)) * (2 * θ) /
        (z j - z k)) t (fun j hj =>
          hasDerivAt_jacobiEnsemble_gapFactor x i k j θ t (ht (Finset.mem_filter.mp hj).2))
    convert hf using 1
    congr 1
    by_cases hki : k = i
    · subst k
      simp only [row, ite_true, eq_self]
      apply Finset.sum_congr rfl
      intro j hj
      have hji := (Finset.mem_filter.mp hj).2.ne'
      simp only [g, hji, ite_false, zero_sub, one_mul, neg_mul]
      rw [← neg_sub (z j) (z i), div_neg, neg_div]
    · simp only [row, ite_eq_right hki, sub_zero, ite_mul, one_mul, zero_mul, ite_div, zero_div,
        Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, g]
  have hsum : (∑ k, row k) = ∑ j ∈ Finset.univ.erase i, g j := by
    unfold row
    have heq (k : Fin n) :
        (if k = i then ∑ j ∈ Finset.univ.filter (fun j => i < j), g j
          else if k < i then g k else 0) =
        (if k = i then ∑ j ∈ Finset.univ.filter (fun j => i < j), g j else 0) +
          (if k < i then g k else 0) := by
      by_cases hki : k = i
      · subst k
        simp
      · simp [hki]
    simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_filter]
    rw [Finset.sum_erase _ (f := g) (a := i) (by simp [g])]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [g]
    · simp [h, h.not_gt]
  unfold jacobiEnsembleGapWeight
  exact hsum ▸ hasDerivAt_prod_relative Finset.univ _ row t (fun k _ => hrow k)

private noncomputable def jacobiEnsembleFrozenEndpointWeight (n : ℕ) (a b θ : ℝ)
    (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (x j) ^ (θ * a - 1) * (1 - x j) ^ (θ * b - 1)

private noncomputable def jacobiEnsembleFluxAmplitude (n : ℕ) (a b θ : ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (2 * jacobiEnsembleFrozenEndpointWeight n a b θ i x) *
    (t ^ (θ * a) * (1 - t) ^ (θ * b)) *
    jacobiEnsembleGapWeight n θ (Function.update x i t)

private lemma rpow_eq_rpow_sub_one_mul (u p : ℝ) (h : u ≠ 0 ∨ p ≠ 0) :
    u ^ p = u ^ (p - 1) * u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow (h.resolve_left (not_not_intro rfl))]
  · simpa only [sub_add_cancel] using Real.rpow_add_one hu (p - 1)

private lemma jacobiEnsembleFluxAmplitude_eq (n : ℕ) (a b θ : ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) (h₀ : t ≠ 0 ∨ θ * a ≠ 0)
    (h₁ : 1 - t ≠ 0 ∨ θ * b ≠ 0) :
    jacobiEnsembleFluxAmplitude n a b θ i x t =
      2 * t * (1 - t) * jacobiEnsembleWeight n a b θ (Function.update x i t) := by
  let z := Function.update x i t
  let w : Fin n → ℝ := fun j => (z j) ^ (θ * a - 1) * (1 - z j) ^ (θ * b - 1)
  have hrest : (∏ j ∈ Finset.univ.erase i, w j) =
      jacobiEnsembleFrozenEndpointWeight n a b θ i x := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [w, z, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hi : w i = t ^ (θ * a - 1) * (1 - t) ^ (θ * b - 1) := by
    simp only [w, z, Function.update_self]
  change
    (2 * jacobiEnsembleFrozenEndpointWeight n a b θ i x) *
        (t ^ (θ * a) * (1 - t) ^ (θ * b)) * jacobiEnsembleGapWeight n θ z =
      2 * t * (1 - t) * ((∏ j, w j) * jacobiEnsembleGapWeight n θ z)
  rw [← Finset.prod_erase_mul Finset.univ w (Finset.mem_univ i), hrest, hi,
    rpow_eq_rpow_sub_one_mul t _ h₀, rpow_eq_rpow_sub_one_mul (1 - t) _ h₁]
  ring

private lemma hasDerivAt_relative_rpow {f : ℝ → ℝ} {f' t : ℝ} (e : ℝ)
    (hf : HasDerivAt f f' t) (h₀ : f t ≠ 0) :
    HasDerivAt (fun s => (f s) ^ e) (f t ^ e * (f' * e / f t)) t := by
  convert hf.rpow_const (p := e) (Or.inl h₀) using 1
  rw [Real.rpow_sub_one h₀]
  ring

private lemma hasDerivAt_jacobiEnsembleFluxAmplitude (n : ℕ) (a b θ : ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : Function.update x i t ∈ jacobiEnsembleInterior n)
    (h₀ : t ≠ 0) (h₁ : 1 - t ≠ 0) :
    HasDerivAt (jacobiEnsembleFluxAmplitude n a b θ i x)
      (jacobiEnsembleFluxAmplitude n a b θ i x t *
        (θ * a / t - θ * b / (1 - t) +
          ∑ j ∈ Finset.univ.erase i, (2 * θ) / (t - Function.update x i t j))) t := by
  have hleft := hasDerivAt_relative_rpow (θ * a) (hasDerivAt_id' t) h₀
  have hright := hasDerivAt_relative_rpow (θ * b)
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)) h₁
  have h := (((hleft.fun_mul hright).const_mul
      (2 * jacobiEnsembleFrozenEndpointWeight n a b θ i x)).fun_mul
        (hasDerivAt_jacobiEnsembleGapWeight θ i x t ht.1))
  unfold jacobiEnsembleFluxAmplitude
  simp only [Function.update_self] at h
  convert h using 1
  ring

private lemma jacobiEnsembleFlux_logDerivative_eq_drift (n : ℕ) (a b θ : ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) (h₀ : t ≠ 0) (h₁ : 1 - t ≠ 0) :
    2 * t * (1 - t) *
        (θ * a / t - θ * b / (1 - t) +
          ∑ j ∈ Finset.univ.erase i, (2 * θ) / (t - Function.update x i t j)) =
      jacobiItoDrift n a b θ (Function.update x i t) i := by
  simp only [jacobiItoDrift, Function.update_self, mul_add, Finset.mul_sum]
  have hsum (j : Fin n) :
      2 * t * (1 - t) * (2 * θ / (t - Function.update x i t j)) =
        2 * θ * (2 * t * (1 - t) / (t - Function.update x i t j)) := by ring
  simp_rw [hsum]
  congr 1
  field_simp
  ring

/-- The derivative of the true coordinate flux is the weight times the source
generator contribution in that coordinate. -/
lemma hasDerivAt_jacobiEnsembleFlux (n : ℕ) (a b θ : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ)
    (ht : Function.update x i t ∈ jacobiEnsembleInterior n) :
    HasDerivAt (fun s => jacobiEnsembleFlux n a b θ p i (Function.update x i s))
      (jacobiEnsembleWeightedRate n a b θ p i (Function.update x i t)) t := by
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa only [Function.update_self] using ht.2 i
  have h₀ : t ≠ 0 := ht'.1.ne'
  have h₁ : 1 - t ≠ 0 := (sub_pos.mpr ht'.2).ne'
  have h := (hasDerivAt_jacobiEnsembleFluxAmplitude n a b θ i x t ht h₀ h₁).fun_mul
    (hasDerivAt_polynomial_update n (pderiv i p) x i t)
  have hEq : (fun s => jacobiEnsembleFlux n a b θ p i (Function.update x i s)) =ᶠ[nhds t]
      (fun s => jacobiEnsembleFluxAmplitude n a b θ i x s *
        eval (Function.update x i s) (pderiv i p)) := by
    filter_upwards [isOpen_Ioo.eventually_mem ht'] with s hs
    rw [jacobiEnsembleFluxAmplitude_eq n a b θ i x s (Or.inl hs.1.ne')
      (Or.inl (sub_pos.mpr hs.2).ne'), jacobiEnsembleFlux, Function.update_self]
  convert h.congr_of_eventuallyEq hEq using 1
  rw [jacobiEnsembleFluxAmplitude_eq n a b θ i x t (Or.inl h₀) (Or.inl h₁)]
  rw [mul_right_comm (2 * t * (1 - t)), jacobiEnsembleFlux_logDerivative_eq_drift n a b θ i x t h₀ h₁]
  simp only [jacobiEnsembleWeightedRate, Function.update_self]
  ring

/-- An updated coordinate gives a continuous flux, including when it meets the
boundary of the ordered chamber. -/
lemma continuous_jacobiEnsembleFlux_update (n : ℕ) (a b θ : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (x : Fin n → ℝ) (haθ : 0 < θ * a) (hbθ : 0 < θ * b) (hθ : 0 < θ) :
    Continuous (fun t => jacobiEnsembleFlux n a b θ p i (Function.update x i t)) := by
  have hu : Continuous (fun t : ℝ => Function.update x i t) :=
    continuous_const.update i continuous_id
  have hgap : Continuous (fun t => jacobiEnsembleGapWeight n θ (Function.update x i t)) :=
    continuous_finsetProd _ fun k _ => continuous_finsetProd _ fun j _ =>
      ((((continuous_apply j).comp hu).sub ((continuous_apply k).comp hu)).abs).rpow_const
        (fun _ => Or.inr (by positivity))
  have hleft := Real.continuous_rpow_const (le_of_lt haθ)
  have hright : Continuous (fun t : ℝ => (1 - t) ^ (θ * b)) :=
    (Real.continuous_rpow_const (le_of_lt hbθ)).comp (continuous_const.sub continuous_id)
  have hc : Continuous (fun _ : ℝ => 2 * jacobiEnsembleFrozenEndpointWeight n a b θ i x) :=
    continuous_const
  have h := ((hc.mul (hleft.mul hright)).mul hgap).mul ((pderiv i p).continuous_eval.comp hu)
  convert h using 1
  funext t
  rw [jacobiEnsembleFlux, Function.update_self,
    ← jacobiEnsembleFluxAmplitude_eq n a b θ i x t (Or.inr haθ.ne') (Or.inr hbθ.ne')]
  rfl

/-- On the boundary of a nonempty coordinate slice, the original flux vanishes
at endpoint and collision contacts. -/
lemma jacobiEnsembleFlux_update_eq_zero_on_boundary (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ)
    (hθ : 0 < θ) (hx : x ∈ jacobiEnsembleInterior n) (t : ℝ)
    (ht : Function.update x i t ∈ orderedUnitCube n)
    (ht' : Function.update x i t ∉ jacobiEnsembleInterior n) :
    jacobiEnsembleFlux n a b θ p i (Function.update x i t) = 0 := by
  let z := Function.update x i t
  have hzi : z i = t := Function.update_self i t x
  by_cases h₀ : t = 0
  · simp [jacobiEnsembleFlux, h₀]
  by_cases h₁ : t = 1
  · simp [jacobiEnsembleFlux, h₁]
  have hle₀ : 0 ≤ t := by simpa only [Pi.zero_apply, Function.update_self] using ht.2.1 i
  have hle₁ : t ≤ 1 := by simpa only [Pi.one_apply, Function.update_self] using ht.2.2 i
  have hcoords (j : Fin n) : z j ∈ Ioo (0 : ℝ) 1 := by
    by_cases hj : j = i
    · rw [hj, hzi]
      exact ⟨lt_of_le_of_ne hle₀ (Ne.symm h₀), lt_of_le_of_ne hle₁ h₁⟩
    · simpa only [z, Function.update_of_ne hj] using hx.2 j
  have hstrict : ¬ StrictMono z := fun h => ht' ⟨h, hcoords⟩
  have hcontact : ∃ k j, k < j ∧ z k = z j := by
    by_contra! hneq
    exact hstrict (fun k j hkj => lt_of_le_of_ne (ht.1 hkj.le) (hneq k j hkj))
  obtain ⟨k, j, hkj, hcontact⟩ := hcontact
  have hgap : jacobiEnsembleGapWeight n θ z = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩)
    have hpow : 2 * θ ≠ 0 := (mul_pos (by norm_num) hθ).ne'
    rw [hcontact, sub_self, abs_zero, Real.zero_rpow hpow]
  change 2 * z i * (1 - z i) *
    ((∏ j, (z j) ^ (θ * a - 1) * (1 - z j) ^ (θ * b - 1)) *
      jacobiEnsembleGapWeight n θ z) * eval z (pderiv i p) = 0
  rw [hgap, mul_zero, mul_zero, zero_mul]

end LaguerreGeneral.Internal
