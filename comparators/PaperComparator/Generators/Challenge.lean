import LaguerreGeneral.Definitions

-- The target proofs must be absent from the challenge environment.
assert_not_exists
  LaguerreGeneral.laguerre_intertwining_symmetricPolynomial
  LaguerreGeneral.jacobi_intertwining_symmetricPolynomial

open LaguerreGeneral

namespace PaperComparator

/-- Equation (21), symmetric-polynomial form. -/
theorem laguerre_intertwining_symmetricPolynomial
    (n : ℕ) (hn : 0 < n) (β θ d : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (hd : 2 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x)
    : laguerreGeneratorExpr (n + 1) (d - 2) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ
        (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x :=
  by sorry

/-- Equation (22), symmetric-polynomial form. -/
theorem jacobi_intertwining_symmetricPolynomial
    (n : ℕ) (hn : 0 < n) (β θ a b : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hxs : StrictMono x)
    : jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ
        (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x :=
  by sorry

end PaperComparator
