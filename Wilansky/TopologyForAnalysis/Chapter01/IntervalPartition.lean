import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Set

private structure Bracket (points : Set ℝ) where
  lower : ℝ
  upper : ℝ
  lowerMem : lower ∈ points
  upperMem : upper ∈ points
  separated : lower < upper

private theorem escapeEnumeration {points : Set ℝ}
    (between : ∀ x ∈ points, ∀ y ∈ points, x < y → ∃ z ∈ points, x < z ∧ z < y)
    (initial : Bracket points) (list : ℕ → ℝ) :
    ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ points) ∧ BddAbove (range seq) ∧
      sSup (range seq) ∉ range list := by
  have shrink (stage : ℕ) (current : Bracket points) :
      ∃ next : Bracket points, current.lower ≤ next.lower ∧ next.upper ≤ current.upper ∧
        list stage ∉ Icc next.lower next.upper := by
    obtain ⟨middle, middleMem, above, below⟩ :=
      between _ current.lowerMem _ current.upperMem current.separated
    rcases lt_or_ge (list stage) middle with before | after
    · exact ⟨⟨middle, current.upper, middleMem, current.upperMem, below⟩, above.le, le_rfl,
        fun inside => before.not_ge inside.1⟩
    · obtain ⟨early, earlyMem, step, earlier⟩ := between _ current.lowerMem _ middleMem above
      exact ⟨⟨current.lower, early, current.lowerMem, earlyMem, step⟩, le_rfl,
        (earlier.trans below).le, fun inside => (earlier.trans_le after).not_ge inside.2⟩
  choose next step using shrink
  let windows : ℕ → Bracket points := Nat.rec initial next
  let lower := fun n => (windows n).lower
  let upper := fun n => (windows n).upper
  have rising : Monotone lower := monotone_nat_of_le_succ fun n => (step n (windows n)).1
  have falling : Antitone upper := antitone_nat_of_succ_le fun n => (step n (windows n)).2.1
  have bound (n : ℕ) : upper n ∈ upperBounds (range lower) := by
    rintro _ ⟨k, rfl⟩
    rcases le_total k n with earlier | later
    · exact (rising earlier).trans (windows n).separated.le
    · exact (windows k).separated.le.trans (falling later)
  have bounded : BddAbove (range lower) := ⟨upper 0, bound 0⟩
  refine ⟨lower, fun n => (windows n).lowerMem, bounded, ?_⟩
  rintro ⟨n, listed⟩
  apply (step n (windows n)).2.2
  rw [listed]
  exact ⟨le_csSup bounded (mem_range_self (f := lower) (n + 1)),
    csSup_le (range_nonempty lower) (bound (n + 1))⟩

theorem problem_1_2_206_counterexample :
    ∃ left right : Bool → ℝ,
      Icc (left false) (right false) ≠ Icc (left true) (right true) ∧
      Pairwise (fun i j => Disjoint (Icc (left i) (right i)) (Icc (left j) (right j))) ∧
      (⋃ i, Icc (left i) (right i)) = Icc (0 : ℝ) 1 := by
  let left : Bool → ℝ := fun i => if i then 1 else 0
  let right : Bool → ℝ := fun i => if i then 0 else 1
  have empty : Icc (left true) (right true) = ∅ := Icc_eq_empty_of_lt zero_lt_one
  refine ⟨left, right, ?_, ?_, ?_⟩
  · rw [empty]
    exact (nonempty_Icc.mpr (show left false ≤ right false from zero_le_one)).ne_empty
  · intro i j different
    cases i <;> cases j
    · exact (different rfl).elim
    · rw [empty]; exact disjoint_empty _
    · rw [empty]; exact empty_disjoint _
    · exact (different rfl).elim
  · ext point
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, belongs⟩
      cases i with
      | false => exact belongs
      | true => rw [empty] at belongs; exact False.elim belongs
    · exact fun belongs => ⟨false, belongs⟩
abbrev EmptyIntervalException := problem_1_2_206_counterexample

theorem problem_1_2_206_corrected {Index : Type*} [Countable Index] [Nontrivial Index]
    (left right : Index → ℝ) (ordered : ∀ i, left i ≤ right i)
    (separate : Pairwise fun i j => Disjoint (Icc (left i) (right i)) (Icc (left j) (right j)))
    (a b : ℝ) : (⋃ i, Icc (left i) (right i)) ≠ Icc a b := by
  intro cover
  have included (i : Index) : Icc (left i) (right i) ⊆ Icc a b := by
    rw [← cover]
    exact subset_iUnion (fun j => Icc (left j) (right j)) i
  have leftInside (i : Index) : left i ∈ Icc a b :=
    included i (left_mem_Icc.mpr (ordered i))
  have gap {i j : Index} (earlier : left i < left j) : right i < left j := by
    by_contra! overlap
    exact disjoint_left.mp (separate (ne_of_apply_ne left earlier.ne))
      ⟨earlier.le, overlap⟩ (left_mem_Icc.mpr (ordered j))
  have distinct : Function.Injective left := by
    intro i j same
    by_contra different
    exact disjoint_left.mp (separate different) (left_mem_Icc.mpr (ordered i))
      (by rw [same]; exact left_mem_Icc.mpr (ordered j))
  have between : ∀ x ∈ range left, ∀ y ∈ range left, x < y →
      ∃ z ∈ range left, x < z ∧ z < y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ earlier
    obtain ⟨point, above, below⟩ := exists_between (gap earlier)
    have inside : point ∈ Icc a b :=
      ⟨(leftInside i).1.trans ((ordered i).trans above.le), below.le.trans (leftInside j).2⟩
    rw [← cover] at inside
    obtain ⟨k, belongs⟩ := mem_iUnion.mp inside
    refine ⟨left k, mem_range_self _, ?_, lt_of_le_of_lt belongs.1 below⟩
    rcases lt_trichotomy (left i) (left k) with before | same | after
    · exact before
    · have equal := distinct same
      subst k
      exact (above.not_ge belongs.2).elim
    · exact ((gap after).not_ge ((ordered i).trans (above.le.trans belongs.2))).elim
  obtain ⟨first, second, different⟩ := exists_pair_ne Index
  have start : Nonempty (Bracket (range left)) := by
    rcases lt_or_gt_of_ne (distinct.ne different) with before | after
    · exact ⟨⟨_, _, mem_range_self first, mem_range_self second, before⟩⟩
    · exact ⟨⟨_, _, mem_range_self second, mem_range_self first, after⟩⟩
  obtain ⟨initial⟩ := start
  obtain ⟨list, exhaustive⟩ := exists_surjective_nat Index
  obtain ⟨seq, endpoints, bounded, missed⟩ := escapeEnumeration between initial (left ∘ list)
  have inWhole (n : ℕ) : seq n ∈ Icc a b := by
    obtain ⟨i, equal⟩ := endpoints n
    rw [← equal]
    exact leftInside i
  have limitInside : sSup (range seq) ∈ Icc a b := by
    refine ⟨(inWhole 0).1.trans (le_csSup bounded (mem_range_self _)), ?_⟩
    apply csSup_le (range_nonempty seq)
    rintro _ ⟨n, rfl⟩
    exact (inWhole n).2
  rw [← cover] at limitInside
  obtain ⟨owner, lower, upper⟩ := mem_iUnion.mp limitInside
  -- A supremum of left endpoints cannot be strictly inside one of the pieces.
  have isLeft : sSup (range seq) ≤ left owner := by
    apply csSup_le (range_nonempty seq)
    rintro _ ⟨n, rfl⟩
    obtain ⟨i, equal⟩ := endpoints n
    rw [← equal]
    by_contra! later
    exact (gap later).not_ge ((le_csSup bounded ⟨n, equal.symm⟩).trans upper)
  obtain ⟨k, listed⟩ := exhaustive owner
  exact missed ⟨k, (congrArg left listed).trans (le_antisymm lower isLeft)⟩
abbrev NoCountableClosedIntervalPartition := @problem_1_2_206_corrected

end Wilansky.TopologyForAnalysis.Chapter01
