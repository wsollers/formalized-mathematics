import Zorich.MathematicalAnalysis2.Chapter11.IntervalSubdivision
import Mathlib.Topology.Order.DenselyOrdered

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set

-- PDF 125:4–7. The cuts are numbered 0 through last + 1,
-- and the subintervals 0 through last. For a singleton axis
-- retain its one zero-length interval.
structure AxisPartition (a b : ℝ) where
  last : ℕ
  cut : Fin (last + 2) → ℝ
  start : cut 0 = a
  finish : cut (Fin.last (last + 1)) = b
  ordered : Monotone cut
  strict : a < b → StrictMono cut
  singleton : a = b → last = 0

namespace AxisPartition
variable {a b : ℝ} (P : AxisPartition a b)

-- Choose the last left endpoint not exceeding x. At an internal
-- cut this chooses the interval on the right.
theorem locate {x : ℝ} (inside : x ∈ Icc a b) :
    ∃ j : Fin (P.last + 1), P.cut j.castSucc ≤ x ∧ x ≤ P.cut j.succ := by
  let candidates := Finset.univ.filter fun j : Fin (P.last + 1) => P.cut j.castSucc ≤ x
  have first : P.cut (0 : Fin (P.last + 1)).castSucc ≤ x := by
    change P.cut 0 ≤ x
    exact P.start.trans_le inside.1
  have nonempty : candidates.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, first⟩⟩
  let j := candidates.max' nonempty
  refine ⟨j, (Finset.mem_filter.mp (Finset.max'_mem _ nonempty)).2, ?_⟩
  by_cases atEnd : j.val = P.last
  · have finalCut : j.succ = Fin.last (P.last + 1) := Fin.ext (congrArg Nat.succ atEnd)
    rw [finalCut, P.finish]
    exact inside.2
  · let k : Fin (P.last + 1) := ⟨j.val + 1, by omega⟩
    by_contra! past
    have candidate : k ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, past.le⟩
    have later : j < k := Nat.lt_succ_self _
    exact later.not_ge (Finset.le_max' _ _ candidate)

end AxisPartition

variable {n : ℕ} {I : CoordinateInterval n}

-- PDF 125:8–12. Definition 3 keeps the partitions of the
-- coordinate intervals. A cell chooses one piece on each axis.
def definition_11_1_3 (I : CoordinateInterval n) :=
  ∀ i, AxisPartition (I.lower i) (I.upper i)

abbrev IntervalPartition := @definition_11_1_3

namespace IntervalPartition

variable (P : IntervalPartition I)

abbrev Index := ∀ i, Fin ((P i).last + 1)

def cell (j : P.Index) : CoordinateInterval n where
  lower i := (P i).cut (j i).castSucc
  upper i := (P i).cut (j i).succ
  ordered i := (P i).ordered Fin.castSucc_lt_succ.le

theorem cellSubset (j : P.Index) : (P.cell j).points ⊆ I.points := by
  intro x hx i
  have left := (P i).ordered (Fin.zero_le (j i).castSucc)
  have right := (P i).ordered (Fin.le_last (j i).succ)
  rw [(P i).start] at left
  rw [(P i).finish] at right
  exact ⟨left.trans (hx i).1, (hx i).2.trans right⟩

theorem unionCells : I.points = ⋃ j : P.Index, (P.cell j).points := by
  apply Subset.antisymm _ (iUnion_subset P.cellSubset)
  intro x inside
  choose j member using fun i => (P i).locate (x := x i) (inside i)
  exact mem_iUnion.mpr ⟨j, member⟩

end IntervalPartition

theorem CoordinateInterval.interiorPoints (K : CoordinateInterval n) :
    interior K.points = {x | ∀ i, K.lower i < x i ∧ x i < K.upper i} := by
  have product : K.points = univ.pi (fun i => Icc (K.lower i) (K.upper i)) := by
    ext x
    simp only [CoordinateInterval.points, definition_11_1_1, mem_setOf_eq, Set.mem_pi,
      mem_univ, forall_const, mem_Icc]
  rw [product, interior_pi_set finite_univ]
  ext x
  simp [Set.mem_pi, interior_Icc]

namespace IntervalPartition
variable (P : IntervalPartition I)

-- At a coordinate where the indices differ, the earlier interval
-- ends no later than the start of the other.
theorem disjointInteriors : Pairwise fun j k : P.Index =>
    Disjoint (interior (P.cell j).points) (interior (P.cell k).points) := by
  intro j k different
  rw [CoordinateInterval.interiorPoints, CoordinateInterval.interiorPoints]
  apply Set.disjoint_left.mpr
  intro x inFirst inSecond
  apply different
  funext i
  rcases lt_trichotomy (j i) (k i) with before | same | after
  · have separated : (P.cell j).upper i ≤ (P.cell k).lower i :=
      (P i).ordered (show (j i).succ ≤ (k i).castSucc from before)
    exact False.elim ((lt_trans (inSecond i).1 (inFirst i).2).not_ge separated)
  · exact same
  · have separated : (P.cell k).upper i ≤ (P.cell j).lower i :=
      (P i).ordered (show (k i).succ ≤ (j i).castSucc from after)
    exact False.elim ((lt_trans (inFirst i).1 (inSecond i).2).not_ge separated)

end IntervalPartition

-- PDF 125:4–12. The direct products give the representation of
-- Definition 3, with the separation required in Lemma 1(b).
theorem p125_l04 (P : IntervalPartition I) :
    I.points = (⋃ j : P.Index, (P.cell j).points) ∧
    Pairwise fun j k : P.Index =>
      Disjoint (interior (P.cell j).points) (interior (P.cell k).points) :=
  ⟨P.unionCells, P.disjointInteriors⟩

abbrev DirectProductsPartitionTheInterval := @p125_l04

end Zorich.MathematicalAnalysis2.Chapter11
