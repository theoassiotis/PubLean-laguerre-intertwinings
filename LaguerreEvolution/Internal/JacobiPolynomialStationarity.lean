module

public import LaguerreEvolution.Internal.JacobiSourceMarkovKernel
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import LaguerreEvolution.Internal.CompactProcessPolynomialMean
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Stationarity of the actual Jacobi transition kernels via their polynomial moments. -/

public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LaguerreGeneral.Internal

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def orderedDegreeMean (k : ℕ) (μ : Measure (orderedUnitCube n))
    [IsFiniteMeasure μ] : symmetricDegreeSubmodule n k →ₗ[ℝ] ℝ :=
  (cubePolynomialMean n μ Subtype.val measurable_subtype_coe.aemeasurable
    (Filter.Eventually.of_forall fun x => x.property.2)).comp
    (symmetricDegreeSubmodule n k).subtype

private lemma orderedDegreeMean_apply (k : ℕ) (μ : Measure (orderedUnitCube n))
    [IsFiniteMeasure μ] (p : symmetricDegreeSubmodule n k) :
    orderedDegreeMean k μ p = ∫ x, MvPolynomial.eval x.val p.val ∂μ := rfl

private lemma orderedDegreeMean_eq_of_constant (k : ℕ) (μ : Measure (orderedUnitCube n))
    [IsProbabilityMeasure μ] (p : symmetricDegreeSubmodule n k) (c : ℝ)
    (hp : p.val = MvPolynomial.C c) : orderedDegreeMean k μ p = c := by
  simp [orderedDegreeMean_apply, hp]

lemma jacobiSourceTransitionKernel_comp_moment (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (μ : Measure (orderedUnitCube n)) [IsFiniteMeasure μ] (T : ℝ≥0)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val ∂(jacobiSourceTransitionKernel D a b θ ha hb hθ T ∘ₘ μ)) =
      ∫ x, MvPolynomial.eval x.val
        (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val ∂μ := by
  have hp := integrable_orderedPolynomialEval n p.val
    (jacobiSourceTransitionKernel D a b θ ha hb hθ T ∘ₘ μ)
  rw [Measure.comp_eq_comp_const_apply] at hp ⊢
  rw [Kernel.integral_comp hp, Kernel.const_apply]
  simp_rw [jacobiSourceTransitionKernel_moment]

/-- A finite measure is stationary for the actual Jacobi transitions exactly when it
annihilates the generator on every bounded-degree symmetric polynomial space. -/
lemma jacobiSourceTransitionKernel_stationary_iff (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (μ : Measure (orderedUnitCube n)) [IsFiniteMeasure μ] :
    (∀ T : ℝ≥0, jacobiSourceTransitionKernel D a b θ ha hb hθ T ∘ₘ μ = μ) ↔
      ∀ (k : ℕ) (p : symmetricDegreeSubmodule n k),
        (∫ x, MvPolynomial.eval x.val (jacobiDegreeLinearMap n k a b θ p).val ∂μ) = 0 := by
  constructor
  · intro hstat k p
    let A := jacobiDegreeLinearMap n k a b θ
    let m := orderedDegreeMean k μ
    let f : ℝ → ℝ := fun t => m (degreeLinearFlow n k A p t)
    have hconst (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : f t = m p := by
      let T : ℝ≥0 := ⟨t, ht⟩
      have hm := jacobiSourceTransitionKernel_comp_moment D a b θ ha hb hθ μ T k p
      rw [hstat T] at hm
      exact hm.symm
    have hd : HasDerivAt f (m (A p)) 0 := by
      simpa only [degreeLinearFlow_zero] using hasDerivAt_degreeLinearFlow_form n k A p m 0
    have hzero : HasDerivWithinAt f 0 (Ici 0) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) (m p)).hasDerivWithinAt.congr_of_mem hconst (le_refl 0)
    exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hzero.derivWithin (uniqueDiffWithinAt_Ici 0))
  · intro hgen T
    apply orderedCube_measure_eq_of_symmetric_moments n
    intro q hq
    let k := q.totalDegree
    let p : symmetricDegreeSubmodule n k :=
      ⟨q, (mem_symmetricDegreeSubmodule n k q).mpr ⟨hq, le_rfl⟩⟩
    let A := jacobiDegreeLinearMap n k a b θ
    let m := orderedDegreeMean k μ
    let f : ℝ → ℝ := fun t => m (degreeLinearFlow n k A p t)
    have hd (t : ℝ) : HasDerivAt f 0 t := by
      have h := hasDerivAt_degreeLinearFlow_form n k A p m t
      have hz : m (A (degreeLinearFlow n k A p t)) = 0 := hgen k _
      rwa [hz] at h
    have hf := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) (T : ℝ) 0
    have hm := jacobiSourceTransitionKernel_comp_moment D a b θ ha hb hθ μ T k p
    change _ = f (T : ℝ) at hm
    rw [hf] at hm
    simpa only [f, m, p, degreeLinearFlow_zero, orderedDegreeMean_apply] using hm

/-- If each bounded-degree Jacobi generator kernel consists of scalar constants,
any two stationary probability measures for the actual transitions coincide. -/
lemma jacobiSourceTransitionKernel_stationary_unique (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (μ ν : Measure (orderedUnitCube n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hker : ∀ (k : ℕ) (p : symmetricDegreeSubmodule n k),
      jacobiDegreeLinearMap n k a b θ p = 0 → ∃ c : ℝ, p.val = MvPolynomial.C c)
    (hμ : ∀ T : ℝ≥0, jacobiSourceTransitionKernel D a b θ ha hb hθ T ∘ₘ μ = μ)
    (hν : ∀ T : ℝ≥0, jacobiSourceTransitionKernel D a b θ ha hb hθ T ∘ₘ ν = ν) : μ = ν := by
  have hμgen := (jacobiSourceTransitionKernel_stationary_iff D a b θ ha hb hθ μ).mp hμ
  have hνgen := (jacobiSourceTransitionKernel_stationary_iff D a b θ ha hb hθ ν).mp hν
  apply orderedCube_measure_eq_of_symmetric_moments n μ ν
  intro q hq
  let k := q.totalDegree
  let := finiteDimensional_symmetricDegreeSubmodule n k
  let p : symmetricDegreeSubmodule n k :=
    ⟨q, (mem_symmetricDegreeSubmodule n k q).mpr ⟨hq, le_rfl⟩⟩
  let A := jacobiDegreeLinearMap n k a b θ
  let m := orderedDegreeMean k μ
  let v := orderedDegreeMean k ν
  let e : symmetricDegreeSubmodule n k := ⟨MvPolynomial.C 1,
    (mem_symmetricDegreeSubmodule n k _).mpr ⟨MvPolynomial.IsSymmetric.C 1, by simp⟩⟩
  have hme : m e = 1 := orderedDegreeMean_eq_of_constant k μ e 1 rfl
  have hve : v e = 1 := orderedDegreeMean_eq_of_constant k ν e 1 rfl
  have hsurj : Function.Surjective m := fun c => ⟨c • e, by simp [hme]⟩
  have hdim_m : Module.finrank ℝ (LinearMap.range m) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hinj : Function.Injective (m.comp (LinearMap.ker A).subtype) := by
    intro x y hxy
    obtain ⟨c, hc⟩ := hker k x.val (LinearMap.mem_ker.mp x.property)
    obtain ⟨d, hd⟩ := hker k y.val (LinearMap.mem_ker.mp y.property)
    change m x.val = m y.val at hxy
    rw [orderedDegreeMean_eq_of_constant k μ x.val c hc,
      orderedDegreeMean_eq_of_constant k μ y.val d hd] at hxy
    exact Subtype.ext (Subtype.ext (hc.trans (hxy ▸ hd.symm)))
  have hdim_A : Module.finrank ℝ (LinearMap.ker A) ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj
  have hrange : LinearMap.range A = LinearMap.ker m := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro r ⟨s, rfl⟩
      exact LinearMap.mem_ker.mpr (hμgen k s)
    · have hA := A.finrank_range_add_finrank_ker
      have hm := m.finrank_range_add_finrank_ker
      rw [hdim_m] at hm
      omega
  have hp : p - m p • e ∈ LinearMap.range A := by
    rw [hrange, LinearMap.mem_ker]
    simp [hme]
  obtain ⟨s, hs⟩ := hp
  have hv : v (A s) = 0 := hνgen k s
  rw [hs, map_sub, map_smul, hve, smul_eq_mul, mul_one, sub_eq_zero] at hv
  exact hv.symm

end LaguerreGeneral.Internal
