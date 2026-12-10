import LaguerreEvolution.Internal.FaithfulFilteredBrownianBasis
import LaguerreEvolution.Internal.LaguerreSourceMarkovKernel
import LaguerreEvolution.Internal.JacobiSourceMarkovKernel
import LaguerreEvolution.Internal.DixonAndersonNonnegativeKernel
import LaguerreEvolution.Internal.JacobiEnsembleMeasure

open ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal

namespace PaperComparator

/-- The constructed Laguerre transition law, spelled out without importing
the canonical intertwining module. -/
noncomputable abbrev canonicalLaguerreTransitionKernel (n : ℕ)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    Kernel (orderedNonnegativeChamber n) (orderedNonnegativeChamber n) :=
  laguerreSourceTransitionKernel (faithfulFilteredBrownianBasis n) d θ hd hθ T

/-- The constructed Jacobi transition law, with the same choice of Brownian basis. -/
noncomputable abbrev canonicalJacobiTransitionKernel (n : ℕ)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    Kernel (orderedUnitCube n) (orderedUnitCube n) :=
  jacobiSourceTransitionKernel (faithfulFilteredBrownianBasis n) a b θ ha hb hθ T

end PaperComparator
