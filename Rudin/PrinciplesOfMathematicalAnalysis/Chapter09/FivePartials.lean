import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Five
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "P" => ℝ × ℝ
local notation "T" => ℝ × ℝ × ℝ
local notation "Z" => (ℝ × ℝ) × (ℝ × ℝ × ℝ)

theorem example_9_29_partials :
    ∃ (W : Set T) (g : T → P), IsOpen W ∧ (3,2,7) ∈ W ∧
    (∀ y ∈ W, example_9_29_system (g y,y) = 0) ∧
    HasLineDerivAt ℝ g (1/4,-1/2) (3,2,7) (1,0,0) ∧
    HasLineDerivAt ℝ g (1/5,6/5) (3,2,7) (0,1,0) ∧
    HasLineDerivAt ℝ g (-3/20,1/10) (3,2,7) (0,0,1) := by
  obtain ⟨W,g,o,h,c,_,m,d⟩ := example_9_29
  have H := ((c.contDiffAt (o.mem_nhds h)).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨W,g,o,h,m,?_,?_,?_⟩
  · simpa [d] using H.hasLineDerivAt (1,0,0)
  · simpa [d] using H.hasLineDerivAt (0,1,0)
  · simpa [d, neg_div] using H.hasLineDerivAt (0,0,1)
noncomputable abbrev ExplicitSystemPartials := @example_9_29_partials

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
