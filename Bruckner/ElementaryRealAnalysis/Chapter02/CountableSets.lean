import Bruckner.ElementaryRealAnalysis.Chapter02.CountableDecimals
import Bruckner.ElementaryRealAnalysis.Chapter02.CountableEnumeration
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# §2.3 · Countable sets (PDF 59–62)

An enumeration here need not be injective. No sequence has empty range,
so the empty case of Definition 2.5 is included explicitly in the bridge.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Set

abbrev p060_l06 {α : Type*} (S : Set α) : Prop := ∃ x : ℕ → α, range x = S

abbrev SequenceEnumeration := @p060_l06

abbrev definition_2_5 (S : Set ℝ) : Prop := S.Countable

abbrev CountableRealSet := definition_2_5

theorem p061_l22 (S : Set ℝ) : CountableRealSet S ↔ S = ∅ ∨ p060_l06 S := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with he | hs
    · exact Or.inl he
    · obtain ⟨x, hx⟩ := Set.Countable.exists_eq_range h hs
      exact Or.inr ⟨x, hx.symm⟩
  · rintro (rfl | ⟨x, rfl⟩)
    · exact countable_empty
    · exact countable_range x

abbrev CountableIffEmptyOrEnumerated := p061_l22

theorem p061_l26 : CountableRealSet ∅ ∧ ¬ p060_l06 (∅ : Set ℝ) := by
  refine ⟨countable_empty, ?_⟩
  rintro ⟨x, hx⟩
  exact (range_nonempty x).ne_empty hx

abbrev EmptySetIsNotASequenceRange := p061_l26

theorem p062_l13 {α : Type*} (S : Set α) : S.Countable ↔ S.Finite ∨ p060_l06 S := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact Or.inl finite_empty
    · obtain ⟨x, hx⟩ := h.exists_eq_range hs
      exact Or.inr ⟨x, hx.symm⟩
  · rintro (hs | ⟨x, rfl⟩)
    · exact hs.countable
    · exact countable_range x

abbrev CountableObjectsIffFiniteOrEnumerated := @p062_l13

theorem exercise_2_3_3_a {α : Type*} {S T : Set α} (hT : T.Countable) (h : S ⊆ T) :
    S.Countable := by
  exact hT.mono h

abbrev SubsetOfCountable := @exercise_2_3_3_a

theorem exercise_2_3_3_b {α : Type*} {S T : Set α} (hS : S.Countable) (hT : T.Countable) :
    (S ∪ T).Countable := by
  exact hS.union hT

abbrev UnionOfTwoCountableSets := @exercise_2_3_3_b

theorem exercise_2_3_3_c {α : Type*} {S : Set α} (hS : S.Finite) : S.Countable := by
  exact hS.countable

abbrev FiniteImpliesCountable := @exercise_2_3_3_c

theorem exercise_2_3_5 (S : Set ℝ) (hS : S.Nonempty) (x : ℕ → ℝ) (h : S ⊆ range x) :
    p060_l06 S := by
  obtain ⟨y, hy⟩ := ((countable_range x).mono h).exists_eq_range hS
  exact ⟨y, hy.symm⟩

abbrev EnumerateCoveredNonemptySet := exercise_2_3_5

-- Empty rows need not be ranges: padding the rows is harmless for a cover.
theorem note_2_3_4 (S : ℕ → Set ℝ) (h : ∀ n, (S n).Countable) :
    ∃ x : ℕ → ℝ, (⋃ n, S n) ⊆ range x := by
  let row (i : ℕ) := enumerateCountable (h i) 0
  refine ⟨fun k => row k.unpair.1 k.unpair.2, ?_⟩
  intro a ha
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := subset_range_enumerate (h i) 0 hi
  exact ⟨Nat.pair i j, by simpa only [Nat.unpair_pair] using hj⟩

abbrev InterleaveCountablyManyRows := note_2_3_4

theorem exercise_2_3_4 (S : ℕ → Set ℝ) (h : ∀ n, (S n).Countable) :
    (⋃ n, S n).Countable := by
  exact countable_iUnion h

abbrev CountablyManyCountableSets := exercise_2_3_4

theorem note_2_3_1 (a b : ℝ) (hab : a < b) :
    BijOn (fun x => (x - a) / (b - a)) (Ioo a b) (Ioo 0 1) := by
  have hp := sub_pos.mpr hab
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨div_pos (sub_pos.mpr hx.1) hp, (div_lt_one hp).mpr (by linarith [hx.2])⟩
  · intro x _ y _ h
    have he : x - a = y - a := (div_left_inj' hp.ne').mp h
    linarith
  · intro y hy
    refine ⟨a + y * (b - a), ⟨lt_add_of_pos_right _ (mul_pos hy.1 hp), ?_⟩, ?_⟩
    · have ht := mul_lt_mul_of_pos_right hy.2 hp
      linarith
    · dsimp only
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hp.ne']

abbrev NormalizeOpenInterval := note_2_3_1

theorem exercise_2_3_1 (hu : ¬ p060_l06 (Ioo (0 : ℝ) 1)) (a b : ℝ) (hab : a < b) :
    ¬ p060_l06 (Ioo a b) ∧ ¬ p060_l06 (Ico a b) ∧
      ¬ p060_l06 (Ioc a b) ∧ ¬ p060_l06 (Icc a b) := by
  have h (S : Set ℝ) (hs : Ioo a b ⊆ S) : ¬ p060_l06 S := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := exercise_2_3_5 _ (nonempty_Ioo.mpr hab) x (by rw [hx]; exact hs)
    apply hu
    refine ⟨(fun z => (z - a) / (b - a)) ∘ y, ?_⟩
    rw [range_comp, hy, (note_2_3_1 a b hab).image_eq]
  exact ⟨h _ (Subset.refl _), h _ Ioo_subset_Ico_self, h _ Ioo_subset_Ioc_self,
    h _ Ioo_subset_Icc_self⟩

abbrev UnitIntervalReduction := exercise_2_3_1

theorem theorem_2_4 (a b : ℝ) (x : ℕ → ℝ) : range x ≠ Ioo a b := by
  intro hx
  have hab := nonempty_Ioo.mp (show (Ioo a b).Nonempty by rw [← hx]; exact range_nonempty x)
  have hu : ¬ p060_l06 (Ioo (0 : ℝ) 1) := by
    rintro ⟨y, hy⟩
    obtain ⟨c, hc, h⟩ := p061_l16 y
    exact h (by rw [hy]; exact hc)
  exact (exercise_2_3_1 hu a b hab).1 ⟨x, hx⟩

abbrev CantorNoOpenIntervalRange := theorem_2_4

theorem p061_l24 (S : Set ℝ) (h : S.Finite) : CountableRealSet S := by
  exact exercise_2_3_3_c h

abbrev FiniteRealSetsAreCountable := p061_l24

theorem p061_l25 :
    (range (fun n : ℕ => (n + 1 : ℝ))).Countable ∧
    (range (fun z : ℤ => (z : ℝ))).Countable ∧
    (range (fun q : ℚ => (q : ℝ))).Countable := by
  obtain ⟨e, _⟩ := example_2_3
  letI : Countable ℚ := Countable.of_equiv ℕ e
  exact ⟨countable_range _, countable_range _, countable_range _⟩

abbrev CountableEmbeddedNumberSystems := p061_l25

theorem p061_l25_interval (S : Set ℝ) (hS : S.OrdConnected) (hnt : S.Nontrivial) :
    ¬ S.Countable := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnt.exists_lt
  intro hc
  have ho : (Ioo a b).Countable := hc.mono (Ioo_subset_Icc_self.trans (hS.out ha hb))
  obtain ⟨x, hx⟩ := ho.exists_eq_range (nonempty_Ioo.mpr hab)
  exact theorem_2_4 a b x hx.symm

abbrev NontrivialRealIntervalsAreUncountable := p061_l25_interval

end Bruckner.ElementaryRealAnalysis.Chapter02
