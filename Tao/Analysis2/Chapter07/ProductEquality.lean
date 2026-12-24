import Tao.Analysis2.Chapter07.ConstructedSpace
import Tao.Analysis2.Chapter07.ProductCovers

/-! The stronger assertion following Exercise 7.2.2, PDF 168.
At each point of the first factor the active second boxes must
cover the second set. Integrate their total cost as a function
of the first coordinate. Neither factor set need be measurable. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal Classical

variable {n m : ℕ}

def firstBox (B : BoxData (n+m)) : BoxData n :=
  ⟨fun i => B.lo (i.castAdd m),fun i => B.hi (i.castAdd m),fun _ => B.ordered _⟩

def secondBox (B : BoxData (n+m)) : BoxData m :=
  ⟨fun i => B.lo (i.natAdd n),fun i => B.hi (i.natAdd n),fun _ => B.ordered _⟩

theorem splitProductCost (B : BoxData (n+m)) :
    cost (firstBox B) * cost (secondBox B) = cost B := by
  rw [cost,cost,cost,← ENNReal.ofReal_mul (boxVolume_nonneg _)]
  exact congrArg ENNReal.ofReal (Fin.prod_univ_add (a := n) (b := m)
    (fun i => B.hi i - B.lo i)).symm

theorem activeFiberBound [NeZero m] {J : Type} [Countable J]
    {A : Set (Coordinates n)} {B : Set (Coordinates m)}
    {U : J → BoxData (n+m)} (h : Covers U (paired A B)) {x : Coordinates n} (hx : x ∈ A) :
    outer B ≤ ∑' j, (inside (firstBox (U j))).indicator (fun _ => cost (secondBox (U j))) x := by
  let Z : BoxData m := ⟨0,0,le_rfl⟩
  have hz : cost Z = 0 := by
    rw [cost,(p161_l39 Z (i := 0) rfl).2,ENNReal.ofReal_zero]
  let V (j) := if x ∈ inside (firstBox (U j)) then secondBox (U j) else Z
  have hv : Covers V B := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h (show Fin.append x y ∈ paired A B from ⟨x,hx,y,hy,rfl⟩))
    have ha : x ∈ inside (firstBox (U j)) := by
      intro i
      simpa [firstBox] using hj (i.castAdd m)
    refine mem_iUnion.mpr ⟨j,?_⟩
    rw [show V j = secondBox (U j) from if_pos ha]
    intro i
    simpa [secondBox] using hj (i.natAdd n)
  refine (outer_le_cost hv).trans_eq (tsum_congr fun j => ?_)
  by_cases he : x ∈ inside (firstBox (U j)) <;> simp [V,he,hz]

theorem p168_l16 [NeZero n] [NeZero m] (A : Set (Coordinates n)) (B : Set (Coordinates m)) :
    outer (paired A B) = outer A * outer B := by
  refine le_antisymm (exercise_7_2_2 A B) (le_outer ?_)
  intro J hJ U hU
  have h := coverMultiplicity (fun j => firstBox (U j)) (fun j => cost (secondBox (U j)))
    (c := outer B) (A := A) (fun x hx => activeFiberBound hU hx)
  simpa only [splitProductCost] using h

abbrev OuterMeasureOfCartesianProduct := @p168_l16

end

end Tao.Analysis2.Chapter07
