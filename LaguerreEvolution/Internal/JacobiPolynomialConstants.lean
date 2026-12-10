module

public import LaguerreEvolution.Internal.JacobiEnsembleMeasureEnvelope
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory MvPolynomial
open scoped Topology
namespace LaguerreGeneral.Internal

lemma polynomial_eq_zero_of_eval_eq_zero_on_jacobiInterior {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (h : ∀ x ∈ jacobiEnsembleInterior n, eval x p = 0) : p = 0 := by
  obtain ⟨x₀, hx₀⟩ := jacobiEnsembleInterior_nonempty n
  have ha : AnalyticOnNhd ℝ (fun x : Fin n → ℝ => eval x p) univ :=
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (Fin n → ℝ)) p
  have he : (fun x : Fin n → ℝ => eval x p) =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) :=
    Filter.Eventually.mono ((isOpen_jacobiEnsembleInterior n).mem_nhds hx₀) h
  have hall := ha.eq_of_eventuallyEq analyticOnNhd_const he
  apply MvPolynomial.funext
  intro x
  simpa only [map_zero] using congrFun hall x

/-- A real multivariate polynomial whose formal partials are all zero is constant. -/
lemma polynomial_eq_C_of_pderiv_eq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    simp
  · rw [coeff_C_of_ne_zero hm]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
    have hl : Finsupp.single i (1 : ℕ) ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (by simpa using hi)
    let m' := m - Finsupp.single i 1
    have he : m' + Finsupp.single i 1 = m := tsub_add_cancel_of_le hl
    have hc : (pderiv i p).coeff m' = 0 := by simp [h i]
    rw [coeff_pderiv, he] at hc
    exact (mul_eq_zero.mp hc).resolve_right (by positivity)

end LaguerreGeneral.Internal
