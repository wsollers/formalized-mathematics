import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# 1.5 Bounds and the opening of 1.6

PDF 33–34 (printed 11–12), through Example 1.8.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

abbrev definition_1_1 (E : Set ℝ) (m : ℝ) : Prop := m ∈ upperBounds E

abbrev IsRealUpperBound := definition_1_1

abbrev definition_1_2 (E : Set ℝ) (m : ℝ) : Prop := m ∈ lowerBounds E

abbrev IsRealLowerBound := definition_1_2

theorem p033_l06 (E : Set ℝ) : ¬ BddAbove E ↔ ∀ m : ℝ, ∃ x ∈ E, m < x := by
  exact not_bddAbove_iff

abbrev UnboundedAboveByWitnesses := p033_l06

abbrev p033_l16 (E : Set ℝ) : Prop := BddAbove E ∧ BddBelow E

abbrev BoundedRealSet := p033_l16

theorem p033_l18 : upperBounds (∅ : Set ℝ) = Set.univ := by
  exact upperBounds_empty

abbrev EveryRealBoundsEmptySetAbove := p033_l18

theorem p033_l19 : ¬ BddAbove (Set.univ : Set ℝ) := by
  exact not_bddAbove_univ

abbrev RealLineUnboundedAbove := p033_l19

theorem p033_l20 (E : Set ℝ) (hE : BddAbove E) : (upperBounds E).Infinite := by
  obtain ⟨m, hm⟩ := hE
  exact (Set.Ici_infinite m).mono fun _ hx => upperBounds_mono_mem hx hm

abbrev InfinitelyManyRealUpperBounds := p033_l20

/-- Definition 1.3 uses strict comparison only for members different from the maximum. -/
theorem definition_1_3 (E : Set ℝ) (m : ℝ) :
    IsGreatest E m ↔ m ∈ E ∧ ∀ x ∈ E, x ≠ m → x < m := by
  constructor
  · exact fun h => ⟨h.1, fun _ hx hne => lt_of_le_of_ne (h.2 hx) hne⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    intro x hx
    by_cases he : x = m
    · exact he.le
    · exact (h x hx he).le

abbrev MaximumByStrictComparison := definition_1_3

theorem definition_1_4 (E : Set ℝ) (m : ℝ) :
    IsLeast E m ↔ m ∈ E ∧ ∀ x ∈ E, x ≠ m → m < x := by
  constructor
  · exact fun h => ⟨h.1, fun _ hx hne => lt_of_le_of_ne (h.2 hx) (Ne.symm hne)⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    intro x hx
    by_cases he : x = m
    · exact he.symm.le
    · exact (h x hx he).le

abbrev MinimumByStrictComparison := definition_1_4

theorem p033_l21 (E : Set ℝ) (m : ℝ) (hm : IsLeast E m) : definition_1_2 E m := by
  exact hm.2

abbrev MinimumIsLowerBound := p033_l21

theorem p034_l05 : Set.Icc (0 : ℝ) 1 = {x : ℝ | 0 ≤ x ∧ x ≤ 1} := by
  rfl

abbrev ClosedUnitIntervalByInequalities := p034_l05

theorem p034_l06 (E : Set ℝ) (m : ℝ) (hm : IsGreatest E m) : definition_1_1 E m := by
  exact hm.2

abbrev MaximumIsUpperBound := p034_l06

theorem example_1_5 :
    IsGreatest (Set.Icc (0 : ℝ) 1) 1 ∧ IsLeast (Set.Icc (0 : ℝ) 1) 0 ∧
    1 ∈ upperBounds (Set.Icc (0 : ℝ) 1) ∧ 0 ∈ lowerBounds (Set.Icc (0 : ℝ) 1) ∧
    ∀ m : ℝ, 1 < m → m ∈ upperBounds (Set.Icc (0 : ℝ) 1) := by
  have hmax := isGreatest_Icc (zero_le_one : (0 : ℝ) ≤ 1)
  have hmin := isLeast_Icc (zero_le_one : (0 : ℝ) ≤ 1)
  exact ⟨hmax, hmin, p034_l06 _ _ hmax, p033_l21 _ _ hmin,
    fun _ hm => upperBounds_mono_mem hm.le hmax.2⟩

abbrev ClosedUnitIntervalExtrema := example_1_5

theorem p034_l11 : Set.Ioo (0 : ℝ) 1 = {x : ℝ | 0 < x ∧ x < 1} := by
  rfl

abbrev OpenUnitIntervalByInequalities := p034_l11

theorem example_1_6 :
    (¬ ∃ m, IsGreatest (Set.Ioo (0 : ℝ) 1) m) ∧
    (¬ ∃ m, IsLeast (Set.Ioo (0 : ℝ) 1) m) ∧
    1 ∈ upperBounds (Set.Ioo (0 : ℝ) 1) ∧ 0 ∈ lowerBounds (Set.Ioo (0 : ℝ) 1) ∧
    1 ∉ Set.Ioo (0 : ℝ) 1 ∧ 0 ∉ Set.Ioo (0 : ℝ) 1 := by
  have hu := isLUB_Ioo (zero_lt_one : (0 : ℝ) < 1)
  have hl := isGLB_Ioo (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨?_, ?_, hu.1, hl.1, Set.right_notMem_Ioo, Set.left_notMem_Ioo⟩
  · rintro ⟨m, hm⟩
    exact (Set.mem_Ioo.mp hm.1).2.not_ge (hu.2 hm.2)
  · rintro ⟨m, hm⟩
    exact (Set.mem_Ioo.mp hm.1).1.not_ge (hl.2 hm.2)

abbrev OpenUnitIntervalWithoutExtrema := example_1_6

/-- Embedding `n` as `n + 1` starts this set of reals at one. -/
theorem example_1_7 :
    let N := Set.range (fun n : ℕ => (n : ℝ) + 1)
    IsLeast N 1 ∧ (¬ ∃ m, IsGreatest N m) ∧ BddBelow N ∧ ¬ BddAbove N := by
  intro N
  have hmin : IsLeast N 1 := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    rintro x ⟨n, rfl⟩
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hu : ¬ BddAbove N := by
    apply (p033_l06 N).mpr
    intro m
    obtain ⟨n, hn⟩ := exists_nat_gt m
    exact ⟨(n : ℝ) + 1, ⟨n, rfl⟩, hn.trans (lt_add_one _)⟩
  exact ⟨hmin, fun ⟨_, hm⟩ => hu hm.bddAbove, hmin.bddBelow, hu⟩

abbrev PositiveNaturalsBoundedOnlyBelow := example_1_7

/-! ### 1.6: maxima and least upper bounds -/

theorem p034_l22 (E : Set ℝ) (m : ℝ) (hm : IsGreatest E m) : IsLUB E m := by
  exact hm.isLUB

abbrev MaximumIsLeastUpperBound := p034_l22

theorem p034_l26 :
    ∃ E : Set ℝ, E.Nonempty ∧ BddAbove E ∧ ¬ ∃ m, IsGreatest E m := by
  exact ⟨Set.Ioo 0 1, Set.nonempty_Ioo.mpr zero_lt_one, bddAbove_Ioo, example_1_6.1⟩

abbrev BoundedAboveWithoutMaximum := p034_l26

/-- The nonempty qualification is necessary for a real, rather than extended, bound. -/
theorem p034_l27 (E : Set ℝ) (hb : BddAbove E) : (∃ m, IsLUB E m) ↔ E.Nonempty := by
  exact ⟨fun ⟨_, hm⟩ => hm.nonempty, fun hE => Real.exists_isLUB hE hb⟩

abbrev BoundedAboveHasRealSupremumIffNonempty := p034_l27

theorem example_1_8 :
    (¬ ∃ m, IsGreatest (Set.Ioo (0 : ℝ) 1) m) ∧
    IsLUB (Set.Ioo (0 : ℝ) 1) 1 ∧ (upperBounds (Set.Ioo (0 : ℝ) 1)).Infinite ∧
    2 ∈ upperBounds (Set.Ioo (0 : ℝ) 1) ∧ 1 ∈ upperBounds (Set.Ioo (0 : ℝ) 1) ∧
    1 ∉ Set.Ioo (0 : ℝ) 1 ∧ ¬ IsGreatest (Set.Ioo (0 : ℝ) 1) 1 := by
  have hu := isLUB_Ioo (zero_lt_one : (0 : ℝ) < 1)
  exact ⟨example_1_6.1, hu, p033_l20 _ hu.bddAbove,
    upperBounds_mono_mem (le_of_lt one_lt_two) hu.1, hu.1, Set.right_notMem_Ioo,
    fun hm => Set.right_notMem_Ioo hm.1⟩

abbrev OpenUnitIntervalSupremumNotMaximum := example_1_8

end Bruckner.ElementaryRealAnalysis.Chapter01
