import Zorich.MathematicalAnalysis2.Chapter10.MixedDifferenceLimit
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialAsMultilinearMap

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology

universe u
variable (K : Type*) [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 101:3–6. The opposite corner of the parallelogram stays
-- fixed. The other two displaced corners merely exchange places.
omit [NormedSpace K Y] in
theorem mixedIncrementSwap (f : X → Y) (x h₁ h₂ : X) (t : ℝ) :
    mixedIncrement K f x h₁ h₂ t = mixedIncrement K f x h₂ h₁ t := by
  unfold mixedIncrement
  rw [add_comm h₁, sub_right_comm]

-- The two mixed quotients coincide at every parameter, so their
-- limits are equal. This gives symmetry of the nested operator.
theorem secondOperatorSwap (twice : x ∈ (definition_10_5_1 K U f 2).domain) (h₁ h₂ : X) :
    let B := (definition_10_5_1 K U f 2).representative x
    (B.val h₁).val h₂ = (B.val h₂).val h₁ := by
  have first := p100_l44_corrected K twice h₁ h₂
  have second := p100_l44_corrected K twice h₂ h₁
  apply tendsto_nhds_unique_of_eventuallyEq first second
  filter_upwards with t
  rw [mixedIncrementSwap K f x h₁ h₂ t]

-- Grouping the two single arguments yields the same statement
-- for the continuous bilinear form of §10.5.1.
theorem p101_l03 (twice : x ∈ (definition_10_5_1 K U f 2).domain) (h₁ h₂ : X) :
    (multilinearDifferential 1 twice).val ![h₁, h₂] =
      (multilinearDifferential 1 twice).val ![h₂, h₁] :=
  secondOperatorSwap K twice h₁ h₂

abbrev SymmetryOfSecondDifferential := @p101_l03

end
end Zorich.MathematicalAnalysis2.Chapter10
