import Zorich.MathematicalAnalysis2.Chapter11.MeasureZeroCovers
import Zorich.MathematicalAnalysis2.Chapter11.RiemannSums

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set
noncomputable section

variable {n : ℕ} {I : CoordinateInterval n}

namespace CoordinateInterval

variable (A B : CoordinateInterval n)

/-- A nonempty intersection is a coordinate interval, possibly flat. -/
def overlap (meets : (A.points ∩ B.points).Nonempty) : CoordinateInterval n where
  lower i := max (A.lower i) (B.lower i)
  upper i := min (A.upper i) (B.upper i)
  ordered i := by
    obtain ⟨x, first, second⟩ := meets
    exact (max_le (first i).1 (second i).1).trans (le_min (first i).2 (second i).2)

theorem overlap_points (meets : (A.points ∩ B.points).Nonempty) :
    (A.overlap B meets).points = A.points ∩ B.points := by
  ext x
  constructor
  · intro inside
    exact ⟨fun i => ⟨(max_le_iff.mp (inside i).1).1, (le_min_iff.mp (inside i).2).1⟩,
      fun i => ⟨(max_le_iff.mp (inside i).1).2, (le_min_iff.mp (inside i).2).2⟩⟩
  · rintro ⟨first, second⟩ i
    exact ⟨max_le (first i).1 (second i).1, le_min (first i).2 (second i).2⟩

-- Extend the double sum over all pairs by zero at empty intersections.
open scoped Classical in
def overlapVolume : ℝ :=
  if meets : (A.points ∩ B.points).Nonempty then (A.overlap B meets).volume else 0

theorem overlapVolume_nonneg : 0 ≤ A.overlapVolume B := by
  unfold overlapVolume
  split
  · exact CoordinateInterval.volume_nonneg _
  · exact le_rfl

theorem overlapVolume_comm : A.overlapVolume B = B.overlapVolume A := by
  unfold overlapVolume
  split
  · rename_i meets
    rw [dif_pos (show (B.points ∩ A.points).Nonempty by rwa [inter_comm])]
    apply Finset.prod_congr rfl
    intro i _
    simp only [overlap, max_comm, min_comm]
  · rename_i misses
    rw [dif_neg (show ¬ (B.points ∩ A.points).Nonempty by rwa [inter_comm])]

end CoordinateInterval

namespace IntervalPartition
variable (P Q : IntervalPartition I)

-- PDF 130:18–22. For a fixed cell i of P take only the nonempty
-- intersections with cells of Q. They still cover the whole cell.
theorem rowVolume (i : P.Index) :
    (P.cell i).volume = ∑ j : Q.Index, (P.cell i).overlapVolume (Q.cell j) := by
  classical
  let meets := fun j => ((P.cell i).points ∩ (Q.cell j).points).Nonempty
  let pieces := fun j : {j // meets j} => (P.cell i).overlap (Q.cell j.val) j.property
  have identity (j : {j // meets j}) :
      (pieces j).points = (P.cell i).points ∩ (Q.cell j.val).points :=
    CoordinateInterval.overlap_points _ _ _
  have partition : (P.cell i).points = ⋃ j, (pieces j).points := by
    ext x
    constructor
    · intro inside
      have covered : x ∈ ⋃ j, (Q.cell j).points := Q.unionCells ▸ P.cellSubset i inside
      obtain ⟨j, member⟩ := mem_iUnion.mp covered
      refine mem_iUnion.mpr ⟨⟨j, x, inside, member⟩, ?_⟩
      rw [identity]
      exact ⟨inside, member⟩
    · intro member
      obtain ⟨j, inside⟩ := mem_iUnion.mp member
      rw [identity] at inside
      exact inside.1
  have subset (j : {j // meets j}) : interior (pieces j).points ⊆
      interior (Q.cell j.val).points := interior_mono (by rw [identity]; exact inter_subset_right)
  have separate : Pairwise fun j k => Disjoint (interior (pieces j).points)
      (interior (pieces k).points) := fun j k different =>
    (Q.disjointInteriors (mt Subtype.ext different)).mono (subset j) (subset k)
  rw [lemma_11_1_1_b _ pieces partition separate]
  let term := fun j => (P.cell i).overlapVolume (Q.cell j)
  have discarded : (∑ j : {j // ¬ meets j}, term j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact dif_neg j.property
  have all := Fintype.sum_subtype_add_sum_subtype meets term
  rw [discarded, add_zero] at all
  apply Eq.trans _ all
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold term CoordinateInterval.overlapVolume
  rw [dif_pos j.property]

-- Choose the same distinguished point in either order. When the
-- intersection is empty this value is immaterial since its weight
-- is zero, but it is still a point of the original domain.
def commonTag (i : P.Index) (j : Q.Index) : I.points :=
  ⟨fun k => max ((P.cell i).lower k) ((Q.cell j).lower k), by
    have corner (R : IntervalPartition I) (a : R.Index) : (R.cell a).lower ∈ I.points :=
      R.cellSubset a (fun k => ⟨le_rfl, (R.cell a).ordered k⟩)
    intro k
    exact ⟨(corner P i k).1.trans (le_max_left _ _),
      max_le (corner P i k).2 (corner Q j k).2⟩⟩

theorem commonTag_mem (i : P.Index) (j : Q.Index)
    (meets : ((P.cell i).points ∩ (Q.cell j).points).Nonempty) :
    (P.commonTag Q i j).val ∈ (P.cell i).points ∩ (Q.cell j).points := by
  rw [← CoordinateInterval.overlap_points _ _ meets]
  exact fun k => ⟨le_rfl, ((P.cell i).overlap (Q.cell j) meets).ordered k⟩

def commonSum (f : I.points → ℝ) :=
  ∑ i : P.Index, ∑ j : Q.Index,
    f (P.commonTag Q i j) * (P.cell i).overlapVolume (Q.cell j)

theorem commonSum_comm (f : I.points → ℝ) : P.commonSum Q f = Q.commonSum P f := by
  unfold commonSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have same : P.commonTag Q i j = Q.commonTag P j i :=
    Subtype.ext (funext fun _ => max_comm _ _)
  rw [same, CoordinateInterval.overlapVolume_comm]

end IntervalPartition

-- PDF 130:23–26. Apply additivity in both orders.
theorem p130_l18 (P Q : IntervalPartition I) :
    (∀ i, (P.cell i).volume = ∑ j, (P.cell i).overlapVolume (Q.cell j)) ∧
    (∀ j, (Q.cell j).volume = ∑ i, (P.cell i).overlapVolume (Q.cell j)) := by
  refine ⟨P.rowVolume Q, fun j => ?_⟩
  rw [Q.rowVolume P j]
  exact Finset.sum_congr rfl fun i _ => CoordinateInterval.overlapVolume_comm _ _

abbrev OriginalVolumesFromCommonSubdivision := @p130_l18

end
end Zorich.MathematicalAnalysis2.Chapter11
