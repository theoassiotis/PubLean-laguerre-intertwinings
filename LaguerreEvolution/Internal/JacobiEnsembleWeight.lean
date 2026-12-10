module

public import LaguerreEvolution.Internal.OrderedMomentDeterminacy
public import LaguerreEvolution.Internal.JacobiItoCoefficients
public import LaguerreGeneral.Internal.VandermondeProducts
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory MvPolynomial
open scoped BigOperators
namespace LaguerreGeneral.Internal

/-- The interior chamber used for the Lebesgue density in equation (3). -/
def jacobiEnsembleInterior (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}

/-- The Lebesgue weight in equation (3), with θ = β/2. -/
noncomputable def jacobiEnsembleWeight (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, (x i) ^ (θ * a - 1) * (1 - x i) ^ (θ * b - 1)) *
  ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x j - x i| ^ (2 * θ)

/-- Coordinate flux for integration by parts. -/
noncomputable def jacobiEnsembleFlux (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  2 * x i * (1 - x i) * jacobiEnsembleWeight n a b θ x * eval x (pderiv i p)

/-- The weighted contribution of a single coordinate to the generator. -/
noncomputable def jacobiEnsembleWeightedRate (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  jacobiEnsembleWeight n a b θ x *
    (2 * x i * (1 - x i) * eval x (pderiv i (pderiv i p)) +
      jacobiItoDrift n a b θ x i * eval x (pderiv i p))

lemma isOpen_jacobiEnsembleInterior (n : ℕ) : IsOpen (jacobiEnsembleInterior n) := by
  have h1 : {x : Fin n → ℝ | StrictMono x} =
      ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {x | x i < x j} else univ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, StrictMono]
    constructor
    · intro h i j
      split_ifs with hij
      · exact h hij
      · exact mem_univ _
    · intro h i j hij
      simpa only [hij, ite_true, mem_ofPred_eq] using h i j
  have h2 : {x : Fin n → ℝ | ∀ i, x i ∈ Ioo (0 : ℝ) 1} =
      ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Ioo 0 1 := by ext; simp
  change IsOpen ({x : Fin n → ℝ | StrictMono x} ∩ {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1})
  rw [h1, h2]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => by
    split_ifs
    · exact isOpen_lt (continuous_apply i) (continuous_apply j)
    · exact isOpen_univ).inter (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i))

lemma jacobiEnsembleInterior_subset_orderedUnitCube (n : ℕ) :
    jacobiEnsembleInterior n ⊆ orderedUnitCube n := fun _ hx =>
  ⟨hx.1.monotone, fun i => (hx.2 i).1.le, fun i => (hx.2 i).2.le⟩

end LaguerreGeneral.Internal
