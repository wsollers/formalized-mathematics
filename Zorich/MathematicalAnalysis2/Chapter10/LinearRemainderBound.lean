import Zorich.MathematicalAnalysis2.Chapter10.FiniteIncrementTheorem

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set
open scoped ENNReal

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x h : X}

-- PDF 92:12–37. The restriction of g to the segment is precisely
-- F(t) = f(x + th) − A(th). Its linear part on an increment h is
-- f′(x + th)h − Ah, with the same remainder as for f.
theorem corollary_10_4_1 (A : continuousLinearSubspace K X Y)
    (domain : IsOpen U) (continuous : ContinuousOn f U)
    (contained : ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x h t ∈ U)
    (d : ∀ t ∈ Ioo (0 : ℝ) 1, definition_10_3_1 U f (segmentPoint K x h t) K) :
    ENNReal.ofReal ‖f (x + h) - f x - A.val h‖ ≤
      (⨆ (t : ℝ) (member : t ∈ Ioo (0 : ℝ) 1),
        linearTransformationNorm (differentialAt (d t member) - A).val) * ENNReal.ofReal ‖h‖ := by
  let g := fun y => f y - A.val (y - x)
  have continuousA : Continuous A.val := A.property
  have continuousG : ContinuousOn g U :=
    continuous.sub (continuousA.comp (continuous_id.sub continuous_const)).continuousOn
  have alongSegment (t : ℝ) (member : t ∈ Ioo (0 : ℝ) 1) :
      ∃ derivative : definition_10_3_1 U g (segmentPoint K x h t) K,
        differentialAt derivative = differentialAt (d t member) - A := by
    obtain ⟨inside, α, expansion⟩ := differentialAt_spec (d t member)
    apply differentialOfExpansion (α := α) inside
    refine ⟨?_, expansion.2⟩
    intro k belongs
    let y := segmentPoint K x h t
    change f (y + k) - A.val (y + k - x) - (f y - A.val (y - x)) =
      ((differentialAt (d t member)).val k - A.val k) + α k
    rw [sub_sub_sub_comm, ← map_sub, sub_sub_sub_cancel_right, add_sub_cancel_left,
      expansion.1 k belongs, add_sub_right_comm]
  choose derivative linearPart using alongSegment
  have bound := theorem_10_4_1 domain continuousG contained derivative
  have compare : segmentDerivativeSup derivative ≤
      ⨆ (t : ℝ) (member : t ∈ Ioo (0 : ℝ) 1),
        linearTransformationNorm (differentialAt (d t member) - A).val := by
    apply iSup₂_le
    intro t member
    apply le_iSup₂_of_le t member
    rw [linearPart t member]
  apply le_trans _ (mul_le_mul_of_nonneg_right compare bot_le)
  simpa only [g, add_sub_cancel_left, sub_self, map_zero, sub_zero, sub_right_comm] using bound

abbrev LinearRemainderIncrementBound := @corollary_10_4_1

end
end Zorich.MathematicalAnalysis2.Chapter10
