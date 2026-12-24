import Tao.Analysis2.Chapter08.RectangleSlices

/-! PDF 202. Inside the square integrate the lengths of the
clipped intervals. Their product is bounded above by the original
area. Over the whole line the product is exactly that area. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {X : Set Line}

theorem rectangleSection (hX : Lebesgue X) (rev : Bool) (B : BoxData 2) (x : Line) :
    NonnegativeMeasurable X (fun y => indicatorValue (inside B) (pointInOrder rev x y)) ∧
    innerIntegral rev X (indicatorValue (inside B)) x =
      outer (X ∩ openSide (!rev) B) * indicatorValue (openSide rev B) x := by
  unfold innerIntegral
  by_cases hx : x ∈ openSide rev B
  · have h : (fun y => indicatorValue (inside B) (pointInOrder rev x y)) =
        indicatorValue (openSide (!rev) B) := by
      funext y
      by_cases hy : y ∈ openSide (!rev) B <;> simp [indicatorValue,p202_l19,hx,hy]
    rw [h,show indicatorValue (openSide rev B) x = 1 from indicator_of_mem hx _,mul_one]
    exact indicatorRestriction hX (sideMeasurable (!rev) B)
  have h : (fun y => indicatorValue (inside B) (pointInOrder rev x y)) = fun _ => 0 := by
    funext y
    simp [indicatorValue,p202_l19,hx]
  rw [h,show indicatorValue (openSide rev B) x = 0 from indicator_of_notMem hx _,mul_zero]
  exact ⟨by simpa using castSimpleMeasurable (zeroSimple hX) (fun _ _ => le_rfl),
    integralZero hX⟩

theorem p202_l39_corrected (hX : Lebesgue X) (rev : Bool) (B : BoxData 2) :
    NonnegativeMeasurable X (innerIntegral rev X (indicatorValue (inside B))) ∧
    iterated rev X (indicatorValue (inside B)) =
      outer (X ∩ openSide rev B) * outer (X ∩ openSide (!rev) B) ∧
    iterated rev X (indicatorValue (inside B)) ≤ cost B := by
  let c := outer (X ∩ openSide (!rev) B)
  have ht : c < ∞ := (lemma_7_2_5_vii inter_subset_right).trans_lt (sideFinite (!rev) B)
  obtain ⟨hm,hi⟩ := indicatorRestriction hX (sideMeasurable rev B)
  have h := measurableScale hm (show 0 ≤ c.toReal from ENNReal.toReal_nonneg)
  have he := scaleIntegral hX (indicatorValue (openSide rev B))
    (show 0 ≤ c.toReal from ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_toReal ht.ne] at h he
  have heq : innerIntegral rev X (indicatorValue (inside B)) =
      fun x => c * indicatorValue (openSide rev B) x :=
    funext fun x => (rectangleSection hX rev B x).2
  rw [iterated,heq,he,hi,mul_comm,p202_l23 rev]
  exact ⟨h,rfl,mul_le_mul (lemma_7_2_5_vii inter_subset_right)
    (lemma_7_2_5_vii inter_subset_right) bot_le bot_le⟩

abbrev IntegrateClippedRectangle := @p202_l39_corrected

theorem wholeRectangle (rev : Bool) (B : BoxData 2) :
    iterated rev univ (indicatorValue (inside B)) = cost B := by
  rw [(p202_l39_corrected p171_l33.2 rev B).2.1,univ_inter,univ_inter,p202_l23 rev]

end

end Tao.Analysis2.Chapter08
