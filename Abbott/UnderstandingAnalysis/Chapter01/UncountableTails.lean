import Abbott.UnderstandingAnalysis.Chapter01.Cardinality
import Abbott.UnderstandingAnalysis.Chapter01.IntervalBijection

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem CountableTailFromCountableApproximations (C : Set ℝ) (a : ℝ)
    (hc : ∀ n : ℕ+, (C ∩ Set.Icc (a + 1/(n:ℝ)) 1).Countable) :
    (C ∩ Set.Icc a 1).Countable := by
  apply (Set.Countable.insert a (Set.countable_iUnion hc)).mono
  intro x hx
  by_cases he : x = a
  · exact Or.inl he
  · have hp : 0 < x-a := by have := hx.2.1; exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm he))
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall (x-a) hp
    exact Or.inr (Set.mem_iUnion.mpr ⟨n, hx.1, by linarith, hx.2.2⟩)

theorem exercise_1_5_10_a (C : Set ℝ) (hC : C ⊆ Set.Icc 0 1) (hu : ¬ C.Countable) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ¬ (C ∩ Set.Icc a 1).Countable := by
  by_contra h
  push Not at h
  apply hu
  have hc : ∀ n : ℕ+, (C ∩ Set.Icc (0 + 1/(n:ℝ)) 1).Countable := by
    intro n
    by_cases hn : (1:ℝ) / (n:ℝ) < 1
    · simpa using h (1/(n:ℝ)) ⟨by positivity, hn⟩
    · apply (Set.countable_singleton (1 : ℝ)).mono
      intro x hx
      simp only [Set.mem_singleton_iff]
      have := hx.2; simp only [zero_add] at this; linarith [this.1, this.2]
  have ht := CountableTailFromCountableApproximations C 0 hc
  simpa only [Set.inter_eq_left.mpr hC] using ht
abbrev UncountableSetHasUncountablePositiveTail := exercise_1_5_10_a

def UncountableTailThresholds (C : Set ℝ) : Set ℝ :=
  {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ (C ∩ Set.Icc a 1).Countable}

theorem exercise_1_5_10_b (C : Set ℝ) (hC : C ⊆ Set.Icc 0 1) (hu : ¬ C.Countable) :
    (C ∩ Set.Icc (sSup (UncountableTailThresholds C)) 1).Countable := by
  obtain ⟨a, ha, hua⟩ := exercise_1_5_10_a C hC hu
  have hne : (UncountableTailThresholds C).Nonempty := ⟨a, ha, hua⟩
  have hb : BddAbove (UncountableTailThresholds C) := ⟨1, fun _ hx => hx.1.2.le⟩
  have haS : a ≤ sSup (UncountableTailThresholds C) := le_csSup hb ⟨ha,hua⟩
  apply CountableTailFromCountableApproximations
  intro n
  let t := sSup (UncountableTailThresholds C) + 1/(n:ℝ)
  have ht : sSup (UncountableTailThresholds C) < t := by
    dsimp [t]
    have hp : (0:ℝ)<1/(n:ℝ) := by positivity
    linarith
  by_cases ht1 : t < 1
  · by_contra hc
    have hm : t ∈ UncountableTailThresholds C := ⟨⟨by linarith [ha.1], ht1⟩,hc⟩
    exact (not_lt_of_ge (le_csSup hb hm)) ht
  · apply (Set.countable_singleton (1 : ℝ)).mono
    intro x hx
    simp only [Set.mem_singleton_iff]
    change x ∈ C ∧ t ≤ x ∧ x ≤ 1 at hx
    linarith [hx.2.1,hx.2.2]
abbrev SupremumThresholdTailIsCountable := exercise_1_5_10_b

theorem exercise_1_5_10_c :
    (Set.range UnitReciprocal).Infinite ∧
    Set.range UnitReciprocal ⊆ Set.Icc (0 : ℝ) 1 ∧
    ∀ a : ℝ, 0 < a → (Set.range UnitReciprocal ∩ Set.Icc a 1).Finite := by
  refine ⟨Set.infinite_range_of_injective UnitReciprocalInjective, ?_, ?_⟩
  · rintro x ⟨n,rfl⟩
    exact ⟨(UnitReciprocalBounds n).1.le, (UnitReciprocalBounds n).2.le⟩
  · intro a ha
    obtain ⟨N, hN⟩ := exists_nat_gt (1/a)
    apply ((Set.finite_Iio N).image UnitReciprocal).subset
    rintro x ⟨⟨n,rfl⟩,hx⟩
    refine ⟨n, ?_, rfl⟩
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hm : a * ((n:ℝ)+2) ≤ 1 := (le_div_iff₀ hn).mp hx.1
    have hb : (n:ℝ)+2 ≤ 1/a := (le_div_iff₀ ha).2 (by nlinarith)
    have hlt : (n:ℝ) < N := by linarith
    exact_mod_cast hlt
abbrev InfiniteVersionOfUncountableTailAssertionFails := exercise_1_5_10_c

end Abbott.UnderstandingAnalysis.Chapter01
