import Tao.Analysis2.Chapter07.IntervalCut

/-! Exercises 7.4.2–3, PDFs 175–176. Split the selected coordinate
as for an interval. The other side lengths are common factors. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ}

def leftCut (B : BoxData n) (i : Fin n) : BoxData n :=
  ⟨B.lo,update B.hi i (clippedZero (B.lo i) (B.hi i)),by
    intro j
    by_cases h : j = i
    · simpa [h] using (clippingBounds (B.ordered i)).1
    · simpa [h] using B.ordered j⟩

def rightCut (B : BoxData n) (i : Fin n) : BoxData n :=
  ⟨update B.lo i (clippedZero (B.lo i) (B.hi i)),B.hi,by
    intro j
    by_cases h : j = i
    · simpa [h] using (clippingBounds (B.ordered i)).2
    · simpa [h] using B.ordered j⟩

theorem inLeftCut {B : BoxData n} {i : Fin n} {x : Coordinates n}
    (hx : x ∈ inside B) (hl : x i ≤ 0) : x ∈ closedBox (leftCut B i) := by
  refine ⟨fun j => (hx j).1.le,fun j => ?_⟩
  by_cases h : j = i
  · simpa [leftCut,h] using clippedLeft (a := B.lo i) (hx i).2.le hl
  · simpa [leftCut,h] using (hx j).2.le

theorem inRightCut {B : BoxData n} {i : Fin n} {x : Coordinates n}
    (hx : x ∈ inside B) (hr : 0 ≤ x i) : x ∈ closedBox (rightCut B i) := by
  refine ⟨fun j => ?_,fun j => (hx j).2.le⟩
  by_cases h : j = i
  · simpa [rightCut,h] using clippedRight (b := B.hi i) (hx i).1.le hr
  · simpa [rightCut,h] using (hx j).1.le

def sideCost (B : BoxData n) (j : Fin n) := ENNReal.ofReal (B.hi j - B.lo j)

theorem factorSide (B : BoxData n) (i : Fin n) :
    cost B = sideCost B i * ∏ j ∈ Finset.univ.erase i, sideCost B j := by
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact ENNReal.ofReal_prod_of_nonneg (fun j _ => sub_nonneg.mpr (B.ordered j))

theorem cutCost (B : BoxData n) (i : Fin n) :
    cost (rightCut B i) + cost (leftCut B i) = cost B := by
  have h (j) (hj : j ∈ Finset.univ.erase i) : j ≠ i := (Finset.mem_erase.mp hj).1
  have he : (∏ j ∈ Finset.univ.erase i, sideCost (rightCut B i) j) =
      ∏ j ∈ Finset.univ.erase i, sideCost B j :=
    Finset.prod_congr rfl fun j hj => by simp [sideCost,rightCut,h j hj]
  have hf : (∏ j ∈ Finset.univ.erase i, sideCost (leftCut B i) j) =
      ∏ j ∈ Finset.univ.erase i, sideCost B j :=
    Finset.prod_congr rfl fun j hj => by simp [sideCost,leftCut,h j hj]
  rw [factorSide (rightCut B i) i,factorSide (leftCut B i) i,factorSide B i,
    he,hf,← add_mul]
  congr 1
  simpa [sideCost,leftCut,rightCut] using cutLengths (B.ordered i)

end

end Tao.Analysis2.Chapter07
