module

public import LaguerreEvolution.Internal.JacobiEnsembleWeight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Coordinate sections of the ordered chamber and the zero-boundary FTC. -/

public section

open Set Function MeasureTheory

namespace LaguerreGeneral.Internal

private lemma ordConnected_jacobiEnsembleInterior_update_preimage {n : ℕ}
    (x : Fin n → ℝ) (i : Fin n) :
    OrdConnected ((fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n) := by
  refine ⟨fun l hl u hu t ht => ?_⟩
  change update x i l ∈ jacobiEnsembleInterior n at hl
  change update x i u ∈ jacobiEnsembleInterior n at hu
  change update x i t ∈ jacobiEnsembleInterior n
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_cases ha : a = i
    · subst a
      have h := hu.1 hab
      rw [update_self, update_of_ne hab.ne'] at h ⊢
      exact ht.2.trans_lt h
    · by_cases hb : b = i
      · subst b
        have h := hl.1 hab
        rw [update_of_ne ha, update_self] at h ⊢
        exact h.trans_le ht.1
      · simpa only [update_of_ne ha, update_of_ne hb] using hl.1 hab
  · intro a
    by_cases ha : a = i
    · subst a
      have hlt : 0 < l := by simpa only [update_self] using (hl.2 i).1
      have hut : u < 1 := by simpa only [update_self] using (hu.2 i).2
      simpa only [update_self, mem_Ioo] using And.intro (hlt.trans_le ht.1) (ht.2.trans_lt hut)
    · simpa only [update_of_ne ha] using hl.2 a

/-- A nonempty coordinate section is an open interval. Its closed interval lies in the
corresponding section of the closed ordered cube. -/
lemma jacobiEnsembleInterior_update_preimage_eq_Ioo {n : ℕ}
    (x : Fin n → ℝ) (i : Fin n)
    (hne : ((fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n).Nonempty) :
    ∃ l u : ℝ, l < u ∧
      (fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n = Ioo l u ∧
      Icc l u ⊆ (fun t : ℝ => update x i t) ⁻¹' orderedUnitCube n := by
  let S := (fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n
  have hsub : S ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    have ht' : update x i t ∈ jacobiEnsembleInterior n := ht
    simpa only [update_self] using ht'.2 i
  have hbelow : BddBelow S := ⟨0, fun _ ht => (hsub ht).1.le⟩
  have habove : BddAbove S := ⟨1, fun _ ht => (hsub ht).2.le⟩
  have hc : Continuous (fun t : ℝ => update x i t) :=
    continuous_const.update i continuous_id
  have hopen : IsOpen S := (isOpen_jacobiEnsembleInterior n).preimage hc
  have hconn : IsConnected S :=
    ⟨hne, isPreconnected_iff_ordConnected.mpr (ordConnected_jacobiEnsembleInterior_update_preimage x i)⟩
  have hInterval : S = Ioo (sInf S) (sSup S) := by
    apply Subset.antisymm _ (hconn.Ioo_csInf_csSup_subset hbelow habove)
    rw [← interior_Icc]
    exact interior_maximal (subset_Icc_csInf_csSup hbelow habove) hopen
  have hlt : sInf S < sSup S := nonempty_Ioo.mp (hInterval ▸ hne)
  refine ⟨sInf S, sSup S, hlt, hInterval, ?_⟩
  rw [← closure_Ioo hlt.ne, ← hInterval]
  exact closure_minimal (fun _ ht => jacobiEnsembleInterior_subset_orderedUnitCube n ht)
    ((isClosed_orderedUnitCube n).preimage hc)

private lemma setIntegral_jacobiEnsembleSection_eq_zero {n : ℕ}
    (i : Fin n) {F G : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hx : x ∈ jacobiEnsembleInterior n)
    (hG : IntegrableOn (fun t : ℝ => G (update x i t))
      ((fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n))
    (hderiv : ∀ t : ℝ, update x i t ∈ jacobiEnsembleInterior n →
      HasDerivAt (fun s : ℝ => F (update x i s)) (G (update x i t)) t)
    (hcont : ContinuousOn (fun t : ℝ => F (update x i t)) (Icc 0 1))
    (hzero : ∀ t : ℝ, update x i t ∈ orderedUnitCube n →
      update x i t ∉ jacobiEnsembleInterior n → F (update x i t) = 0) :
    (∫ t in (fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n,
      G (update x i t)) = 0 := by
  have hne : ((fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n).Nonempty :=
    ⟨x i, by simpa only [mem_preimage, update_eq_self] using hx⟩
  obtain ⟨l, u, hlt, hInterval, hClosed⟩ :=
    jacobiEnsembleInterior_update_preimage_eq_Ioo x i hne
  have hContOnInterval : ContinuousOn (fun t : ℝ => F (update x i t)) (Icc l u) := by
    apply hcont.mono
    intro t ht
    have ht' : update x i t ∈ orderedUnitCube n := hClosed ht
    exact ⟨by simpa only [Pi.zero_apply, update_self] using ht'.2.1 i,
      by simpa only [Pi.one_apply, update_self] using ht'.2.2 i⟩
  have hzL : F (update x i l) = 0 := hzero l (hClosed (left_mem_Icc.mpr hlt.le)) (by
    change l ∉ (fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n
    simp [hInterval])
  have hzU : F (update x i u) = 0 := hzero u (hClosed (right_mem_Icc.mpr hlt.le)) (by
    change u ∉ (fun t : ℝ => update x i t) ⁻¹' jacobiEnsembleInterior n
    simp [hInterval])
  rw [hInterval] at hG ⊢
  have hint : IntervalIntegrable (fun t : ℝ => G (update x i t)) volume l u :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).2 hG
  have hDerivative : ∀ t ∈ Ioo l u,
      HasDerivAt (fun s : ℝ => F (update x i s)) (G (update x i t)) t := by
    intro t ht
    apply hderiv t
    change t ∈ (fun s : ℝ => update x i s) ⁻¹' jacobiEnsembleInterior n
    rwa [hInterval]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hContOnInterval
    hDerivative hint, hzL, hzU, sub_self]

/-- An integrable coordinate derivative has integral zero over the Jacobi chamber when its
primitive extends continuously along the coordinate and vanishes at the ends of each section. -/
theorem setIntegral_jacobiEnsembleInterior_eq_zero_of_hasDerivAt {n : ℕ}
    (i : Fin n) {F G : (Fin n → ℝ) → ℝ}
    (hG : IntegrableOn G (jacobiEnsembleInterior n))
    (hderiv : ∀ x ∈ jacobiEnsembleInterior n,
      HasDerivAt (fun t : ℝ => F (update x i t)) (G x) (x i))
    (hcont : ∀ x ∈ jacobiEnsembleInterior n,
      ContinuousOn (fun t : ℝ => F (update x i t)) (Icc 0 1))
    (hzero : ∀ x ∈ jacobiEnsembleInterior n, ∀ t : ℝ,
      update x i t ∈ orderedUnitCube n → update x i t ∉ jacobiEnsembleInterior n →
        F (update x i t) = 0) :
    (∫ x in jacobiEnsembleInterior n, G x) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
    have he : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
    let H := (jacobiEnsembleInterior (n + 1)).indicator G
    have hS := (isOpen_jacobiEnsembleInterior (n + 1)).measurableSet
    have hH : Integrable H := (integrable_indicator_iff hS).2 hG
    have hHe : Integrable (H ∘ e) ((volume : Measure ℝ).prod volume) :=
      he.integrable_comp_of_integrable hH
    rw [← integral_indicator hS, ← he.integral_comp' H]
    change (∫ z, (H ∘ e) z ∂((volume : Measure ℝ).prod volume)) = 0
    rw [integral_prod_symm (H ∘ e) hHe]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hHe.prod_left_ae] with y hy
    by_cases hnonempty : ∃ t : ℝ, e (t, y) ∈ jacobiEnsembleInterior (n + 1)
    · obtain ⟨t, ht⟩ := hnonempty
      let x := e (t, y)
      have hupdate (s : ℝ) : e (s, y) = update x i s := by
        apply funext
        rw [i.forall_iff_succAbove]
        constructor
        · simp [e]
        · intro j
          simp [e, x]
      let S := (fun s : ℝ => update x i s) ⁻¹' jacobiEnsembleInterior (n + 1)
      have hIndicator : (fun s : ℝ => (H ∘ e) (s, y)) =
          S.indicator (fun s : ℝ => G (update x i s)) := by
        simp_rw [Function.comp_apply, hupdate]
        funext s
        exact (indicator_comp_right (s := jacobiEnsembleInterior (n + 1))
          (g := G) (fun s : ℝ => update x i s)).symm
      have hSm : MeasurableSet S := hS.preimage (continuous_const.update i continuous_id).measurable
      rw [hIndicator, integral_indicator hSm]
      have hGi : IntegrableOn (fun s : ℝ => G (update x i s)) S :=
        (integrable_indicator_iff hSm).mp (hIndicator ▸ hy)
      exact setIntegral_jacobiEnsembleSection_eq_zero i x ht hGi (fun s hs => by
        simpa only [update_self, update_idem] using hderiv (update x i s) hs) (hcont x ht) (hzero x ht)
    · have hEq : (fun s : ℝ => (H ∘ e) (s, y)) = 0 := by
        funext s
        exact indicator_of_notMem (fun hs => hnonempty ⟨s, hs⟩) G
      simp only [hEq, integral_zero', Pi.zero_apply]

end LaguerreGeneral.Internal
