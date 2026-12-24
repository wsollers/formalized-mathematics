import Tao.Analysis2.Chapter08.ClippedRectangles
import Tao.Analysis2.Chapter08.CountableSeries

/-! PDF 202. Apply Corollary 8.2.11 to each section and then
again to the outer integral. The bound only needs the inequality
for intervals extending beyond the sides of the square. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {J : Type} [Countable J] {X : Set Line}
def multiplicity (B : J → BoxData 2) (p : Plane) := ∑' j, indicatorValue (inside (B j)) p

theorem sectionSeries (hX : Lebesgue X) (rev : Bool) (B : J → BoxData 2) (x : Line) :
    NonnegativeMeasurable X (fun y => multiplicity B (pointInOrder rev x y)) ∧
    innerIntegral rev X (multiplicity B) x =
      ∑' j, innerIntegral rev X (indicatorValue (inside (B j))) x :=
  countableSeries hX (g := fun j y => indicatorValue (inside (B j)) (pointInOrder rev x y))
    (fun j => (rectangleSection hX rev (B j) x).1)

theorem p202_l60_corrected (hX : Lebesgue X) (rev : Bool) (B : J → BoxData 2) :
    NonnegativeMeasurable X (innerIntegral rev X (multiplicity B)) ∧
    iterated rev X (multiplicity B) =
      ∑' j, iterated rev X (indicatorValue (inside (B j))) ∧
    iterated rev X (multiplicity B) ≤ ∑' j, cost (B j) := by
  have he : innerIntegral rev X (multiplicity B) =
      fun x => ∑' j, innerIntegral rev X (indicatorValue (inside (B j))) x :=
    funext fun x => (sectionSeries hX rev B x).2
  obtain ⟨hm,hi⟩ := countableSeries hX
    (g := fun j => innerIntegral rev X (indicatorValue (inside (B j))))
    (fun j => (p202_l39_corrected hX rev (B j)).1)
  rw [iterated,he]
  exact ⟨hm,hi,hi.trans_le (ENNReal.tsum_le_tsum fun j =>
    (p202_l39_corrected hX rev (B j)).2.2)⟩

abbrev IntegrateCoverMultiplicity := @p202_l60_corrected

theorem wholeCover (rev : Bool) (B : J → BoxData 2) :
    iterated rev univ (multiplicity B) = ∑' j, cost (B j) :=
  (p202_l60_corrected p171_l33.2 rev B).2.1.trans
    (tsum_congr fun j => wholeRectangle rev (B j))

theorem p202_l75 {E : Set Plane} {ε : ℝ≥0∞} (N : ℕ) (rev : Bool) (B : J → BoxData 2)
    (hc : (∑' j, cost (B j)) ≤ outer E + ε) :
    iterated rev (spanSet N) (multiplicity B) ≤ outer E + ε :=
  (p202_l60_corrected (spanMeasurable N) rev B).2.2.trans hc

abbrev MultiplicityAtMostCoverBudget := @p202_l75

omit [Countable J] in
theorem p203_l04 {E : Set Plane} {B : J → BoxData 2} (hc : Covers B E) (p : Plane) :
    indicatorValue E p ≤ multiplicity B p := by
  by_cases hp : p ∈ E
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (hc hp)
    exact (show indicatorValue E p = indicatorValue (inside (B j)) p by
      simp [indicatorValue,hp,hj]).trans_le
      (ENNReal.le_tsum (f := fun j => indicatorValue (inside (B j)) p) j)
  simp [indicatorValue,hp]

abbrev CoverMultiplicityMajorizesIndicator := @p203_l04

end

end Tao.Analysis2.Chapter08
