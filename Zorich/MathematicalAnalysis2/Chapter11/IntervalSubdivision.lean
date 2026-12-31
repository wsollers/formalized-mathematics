import Zorich.MathematicalAnalysis2.Chapter11.CoordinateIntervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace Zorich.MathematicalAnalysis2.Chapter11
namespace IntervalGrid

open Set Filter Topology
noncomputable section
variable {n : ℕ} {S : Finset ℝ}

-- Include all the endpoints on each axis. At the very first cut
-- give the extra cell a left end outside every interval in the grid.
def previous (S : Finset ℝ) (x : ℝ) : ℝ :=
  if h : (S.filter (· < x)).Nonempty then (S.filter (· < x)).max' h else x - 1

private theorem previous_lt (S : Finset ℝ) (x : ℝ) : previous S x < x := by
  unfold previous
  split
  next h => exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  next => exact sub_lt_self _ zero_lt_one

private theorem previous_spec {a x : ℝ} (cut : a ∈ S) (before : a < x) :
    previous S x ∈ S ∧ a ≤ previous S x := by
  have member : a ∈ S.filter (· < x) := Finset.mem_filter.mpr ⟨cut, before⟩
  have nonempty : (S.filter (· < x)).Nonempty := ⟨a, member⟩
  rw [previous, dif_pos nonempty]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem _ nonempty)).1, Finset.le_max' _ a member⟩

-- Remove the rightmost cell. The lengths telescope even when
-- cuts from other boxes have been inserted between the endpoints.
private theorem sumLengths {a b : ℝ} (left : a ∈ S) (right : b ∈ S) (ordered : a ≤ b) :
    ∑ x ∈ S.filter (fun x => a < x ∧ x ≤ b), (x - previous S x) = b - a := by
  rcases ordered.eq_or_lt with rfl | positive
  · have empty : S.filter (fun x => a < x ∧ x ≤ a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1.not_ge h.2
    rw [empty, Finset.sum_empty, sub_self]
  obtain ⟨cut, lower⟩ := previous_spec left positive
  have upper := previous_lt S b
  have member : b ∈ S.filter (fun x => a < x ∧ x ≤ b) :=
    Finset.mem_filter.mpr ⟨right, positive, le_rfl⟩
  have remove : (S.filter (fun x => a < x ∧ x ≤ b)).erase b =
      S.filter (fun x => a < x ∧ x ≤ previous S b) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨different, hx, above, below⟩
      exact ⟨hx, above, (previous_spec hx (below.lt_of_ne different)).2⟩
    · rintro ⟨hx, above, below⟩
      exact ⟨(below.trans_lt upper).ne, hx, above, below.trans upper.le⟩
  rw [← Finset.sum_erase_add _ _ member, remove, sumLengths left cut lower]
  exact sub_add_sub_cancel' _ _ _
termination_by (S.filter (fun x => a < x ∧ x ≤ b)).card
decreasing_by
  rw [← remove, Finset.card_erase_of_mem member]
  exact Nat.sub_lt (Finset.card_pos.mpr ⟨b, member⟩) Nat.one_pos

def center (S : Finset ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (previous S (x i) + x i) / 2

-- Every cut lies strictly to one side of the midpoint.
private theorem compareCut {a : ℝ} (cut : a ∈ S) (x : Fin n → ℝ) (i : Fin n) :
    (a < x i → a < center S x i) ∧ (x i ≤ a → center S x i < a) := by
  unfold center
  have below := previous_lt S (x i)
  constructor
  · intro before
    linarith [(previous_spec cut before).2]
  · intro after
    linarith

def Includes (S : Finset ℝ) (I : CoordinateInterval n) : Prop :=
  ∀ i, I.lower i ∈ S ∧ I.upper i ∈ S

private theorem insideCell {I : CoordinateInterval n} (cuts : Includes S I)
    (x : Fin n → ℝ) (i : Fin n) :
    (I.lower i ≤ center S x i ∧ center S x i ≤ I.upper i) ↔
      I.lower i < x i ∧ x i ≤ I.upper i := by
  obtain ⟨left, right⟩ := cuts i
  constructor
  · rintro ⟨above, below⟩
    exact ⟨lt_of_not_ge (fun h => above.not_gt ((compareCut left x i).2 h)),
      le_of_not_gt (fun h => below.not_gt ((compareCut right x i).1 h))⟩
  · rintro ⟨above, below⟩
    exact ⟨((compareCut left x i).1 above).le, ((compareCut right x i).2 below).le⟩

theorem centerInterior {I : CoordinateInterval n} (cuts : Includes S I)
    {x : Fin n → ℝ} (inside : center S x ∈ I.points) :
    center S x ∈ interior I.points := by
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ y in 𝓝 (center S x), ∀ i, I.lower i ≤ y i ∧ y i ≤ I.upper i
  apply eventually_all.mpr
  intro i
  obtain ⟨above, below⟩ := (insideCell cuts x i).mp (inside i)
  have strict : center S x i ∈ Ioo (I.lower i) (I.upper i) :=
    ⟨(compareCut (cuts i).1 x i).1 above, (compareCut (cuts i).2 x i).2 below⟩
  have coordinate : ContinuousAt (fun y : Fin n → ℝ => y i) (center S x) :=
    (continuous_apply i).continuousAt
  have near := coordinate.preimage_mem_nhds (isOpen_Ioo.mem_nhds strict)
  exact mem_of_superset near (fun _ h => ⟨h.1.le, h.2.le⟩)

def cellVolume (S : Finset ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, (x i - previous S (x i))

theorem cellVolume_nonneg (S : Finset ℝ) (x : Fin n → ℝ) : 0 ≤ cellVolume S x :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr (previous_lt S (x i)).le

def contribution (S : Finset ℝ) (I : CoordinateInterval n) (x : Fin n → ℝ) : ℝ :=
  I.points.indicator (fun _ => cellVolume S x) (center S x)

-- Distribute the product of sums. A cell contributes its volume
-- exactly when its midpoint belongs to the given interval.
theorem volumeByCells {I : CoordinateInterval n} (cuts : Includes S I) :
    I.volume = ∑ x ∈ Fintype.piFinset (fun _ : Fin n => S), contribution S I x := by
  let length := fun i t => if I.lower i < t ∧ t ≤ I.upper i then t - previous S t else 0
  have sides (i) : I.upper i - I.lower i = ∑ t ∈ S, length i t := by
    rw [← sumLengths (cuts i).1 (cuts i).2 (I.ordered i), Finset.sum_filter]
  change (∏ i, (I.upper i - I.lower i)) = _
  simp_rw [sides]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold contribution
  by_cases inside : center S x ∈ I.points
  · rw [indicator_of_mem inside]
    exact Finset.prod_congr rfl fun i _ => if_pos ((insideCell cuts x i).mp (inside i))
  · rw [indicator_of_notMem inside]
    obtain ⟨i, outside⟩ := not_forall.mp (show ¬ ∀ i,
      I.lower i ≤ center S x i ∧ center S x i ≤ I.upper i from inside)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (mt (insideCell cuts x i).mpr outside))

variable {κ : Type*} [Fintype κ]

theorem commonCuts (I : CoordinateInterval n) (J : κ → CoordinateInterval n) :
    ∃ S, Includes S I ∧ ∀ j, Includes S (J j) := by
  let ends := fun K : CoordinateInterval n =>
    Finset.univ.image K.lower ∪ Finset.univ.image K.upper
  have both (K : CoordinateInterval n) : Includes (ends K) K := by
    intro i
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  refine ⟨ends I ∪ Finset.univ.biUnion (fun j => ends (J j)), ?_, ?_⟩
  · exact fun i => ⟨Finset.mem_union_left _ (both I i).1, Finset.mem_union_left _ (both I i).2⟩
  · intro j i
    have included : ends (J j) ⊆ Finset.univ.biUnion (fun j => ends (J j)) :=
      fun _ h => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩
    exact ⟨Finset.mem_union_right _ (included (both (J j) i).1),
      Finset.mem_union_right _ (included (both (J j) i).2)⟩

end
end IntervalGrid

open Set IntervalGrid

-- PDF 124:18–24. Supplied proof of Lemma 1(b). Cells need only
-- be counted by their centers, which cannot lie on a common face.
theorem lemma_11_1_1_b {n : ℕ} {κ : Type*} [Fintype κ] (I : CoordinateInterval n)
    (J : κ → CoordinateInterval n) (partition : I.points = ⋃ j, (J j).points)
    (separated : Pairwise fun i j => Disjoint (interior (J i).points) (interior (J j).points)) :
    I.volume = ∑ j, (J j).volume := by
  obtain ⟨S, whole, pieces⟩ := commonCuts I J
  rw [volumeByCells whole]
  simp_rw [fun j => volumeByCells (pieces j)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Fintype.piFinset (fun _ : Fin n => S))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold contribution
  by_cases inside : center S x ∈ I.points
  · rw [indicator_of_mem inside]
    rw [partition] at inside
    obtain ⟨j, member⟩ := mem_iUnion.mp inside
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), indicator_of_mem member]
    intro i _ different
    apply indicator_of_notMem
    intro other
    exact Set.disjoint_left.mp (separated different)
      (centerInterior (pieces i) other) (centerInterior (pieces j) member)
  · rw [indicator_of_notMem inside]
    apply Eq.symm
    refine Finset.sum_eq_zero fun j _ => indicator_of_notMem ?_ _
    intro member
    exact inside (partition.symm ▸ mem_iUnion.mpr ⟨j, member⟩)

abbrev AdditivityOfIntervalVolume := @lemma_11_1_1_b

end Zorich.MathematicalAnalysis2.Chapter11
