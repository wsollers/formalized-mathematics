import Abbott.UnderstandingAnalysis.Chapter01.RationalGap
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem exercise_1_3_1_a (A : Set ℝ) (s : ℝ) :
    IsGLB A s ↔ (∀ a ∈ A, s ≤ a) ∧ (∀ b, (∀ a ∈ A, b ≤ a) → b ≤ s) := Iff.rfl
abbrev InfimumDefinitionExercise := exercise_1_3_1_a

theorem exercise_1_3_1_b (A : Set ℝ) (s : ℝ) (hs : s ∈ lowerBounds A) :
    IsGLB A s ↔ ∀ ε > (0 : ℝ), ∃ a ∈ A, a < s + ε := by
  constructor
  · intro h ε hε
    by_contra! hn
    have hh : s + ε ∈ lowerBounds A := hn
    have := h.2 hh
    linarith
  · intro h
    refine ⟨hs, ?_⟩
    intro b hb
    by_contra! hsb
    obtain ⟨a, ha, hlt⟩ := h (b - s) (by linarith)
    have := hb ha
    linarith
abbrev InfimumApproximationCriterion := exercise_1_3_1_b

theorem exercise_1_3_2_a : sSup ({0} : Set ℝ) ≤ sInf ({0} : Set ℝ) := by simp
abbrev SingletonInfimumAtLeastSupremum := exercise_1_3_2_a

theorem exercise_1_3_2_b (A : Set ℝ) (hf : A.Finite) (hi : sInf A ∈ A) :
    sSup A ∈ A := (show A.Nonempty from ⟨sInf A, hi⟩).csSup_mem hf
abbrev FiniteSetCannotOmitOnlyItsSupremum := exercise_1_3_2_b

theorem exercise_1_3_2_c :
    PositiveNaturalReciprocals ⊆ Set.range (fun q : ℚ => (q : ℝ)) ∧
    BddAbove PositiveNaturalReciprocals ∧ BddBelow PositiveNaturalReciprocals ∧
    sSup PositiveNaturalReciprocals ∈ PositiveNaturalReciprocals ∧
    sInf PositiveNaturalReciprocals ∉ PositiveNaturalReciprocals := by
  refine ⟨?_, example_P029L025.1, example_P029L025.2, example_P029L034⟩
  rintro x ⟨n, rfl⟩
  exact ⟨1 / (n : ℚ), by dsimp; simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]⟩
abbrev RationalSubsetAttainingOnlySupremum := exercise_1_3_2_c

theorem exercise_1_3_3_a (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) :
    sSup (lowerBounds A) = sInf A := csSup_lowerBounds_eq_csInf hb hne
abbrev SupremumOfLowerBounds := exercise_1_3_3_a

theorem exercise_1_3_3_b
    (complete : ∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ s, IsLUB S s)
    (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) : ∃ s, IsGLB A s := by
  obtain ⟨s, hs⟩ := complete (lowerBounds A) hb hne.bddAbove_lowerBounds
  exact ⟨s, isLUB_lowerBounds.mp hs⟩
abbrev InfimumExistenceFromSupremumCompleteness := exercise_1_3_3_b

theorem SupremumUnionFamily {ι : Type*} [Nonempty ι] (A : ι → Set ℝ)
    (hne : ∀ i, (A i).Nonempty) (hb : BddAbove (⋃ i, A i)) :
    sSup (⋃ i, A i) = sSup (Set.range (fun i => sSup (A i))) := by
  have hbA (i) : BddAbove (A i) := hb.mono (Set.subset_iUnion A i)
  have he : (⋃ i, A i).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hne i).mono (Set.subset_iUnion A i)
  have h := isLUB_csSup he hb
  have hh : IsLUB (Set.range (fun i => sSup (A i))) (sSup (⋃ i, A i)) := by
    constructor
    · rintro x ⟨i, rfl⟩
      exact csSup_le (hne i) (fun a ha => h.1 (Set.mem_iUnion.mpr ⟨i, ha⟩))
    · intro b hbb
      apply h.2
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact (le_csSup (hbA i) hi).trans (hbb (Set.mem_range_self i))
  exact (hh.csSup_eq (Set.range_nonempty _)).symm

theorem exercise_1_3_4_a_pair (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hba : BddAbove A) (hbb : BddAbove B) : sSup (A ∪ B) = max (sSup A) (sSup B) :=
  csSup_union hba ha hbb hb
abbrev SupremumOfTwoSets := exercise_1_3_4_a_pair

theorem exercise_1_3_4_a_finite (n : ℕ+) (A : {i : ℕ+ // i ≤ n} → Set ℝ)
    (hne : ∀ i, (A i).Nonempty) (hb : ∀ i, BddAbove (A i)) :
    sSup (⋃ i, A i) = sSup (Set.range (fun i => sSup (A i))) ∧
    sSup (Set.range (fun i => sSup (A i))) ∈ Set.range (fun i => sSup (A i)) := by
  letI : Nonempty {i : ℕ+ // i ≤ n} := ⟨⟨n, le_rfl⟩⟩
  let f : {i : ℕ+ // i ≤ n} → Fin ((n : ℕ) + 1) :=
    fun i => ⟨i.1.1, Nat.lt_succ_of_le i.2⟩
  letI : Finite {i : ℕ+ // i ≤ n} := Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Fin.val h)
  have hf : (Set.range (fun i => sSup (A i))).Finite := Set.finite_range _
  have hbound : BddAbove (⋃ i, A i) := by
    obtain ⟨b, hbb⟩ := hf.bddAbove
    refine ⟨b, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (le_csSup (hb i) hi).trans (hbb (Set.mem_range_self i))
  exact ⟨SupremumUnionFamily A hne hbound, (Set.range_nonempty _).csSup_mem hf⟩
abbrev SupremumOfFiniteUnionIsMaximumOfSuprema := exercise_1_3_4_a_finite

theorem exercise_1_3_4_b :
    (∀ n : ℕ+, ({(n : ℝ)} : Set ℝ).Nonempty ∧ BddAbove ({(n : ℝ)} : Set ℝ)) ∧
    ¬ BddAbove (⋃ n : ℕ+, ({(n : ℝ)} : Set ℝ)) := by
  refine ⟨fun n => ⟨Set.singleton_nonempty _, bddAbove_singleton⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨k, hk⟩ := exists_nat_gt b
  have hm : ((⟨k + 1, by omega⟩ : ℕ+) : ℝ) ∈ ⋃ n : ℕ+, ({(n : ℝ)} : Set ℝ) :=
    Set.mem_iUnion.mpr ⟨⟨k + 1, by omega⟩, rfl⟩
  have hh := hb hm
  norm_num at hh
  have hk' : (k : ℝ) < (k : ℝ) + 1 := by linarith
  linarith
abbrev InfiniteUnionMayHaveNoRealSupremum := exercise_1_3_4_b

theorem exercise_P032L016 (A : ℕ+ → Set ℝ) (hne : ∀ i, (A i).Nonempty)
    (hb : BddAbove (⋃ i, A i)) :
    sSup (⋃ i, A i) = sSup (Set.range (fun i => sSup (A i))) :=
  SupremumUnionFamily A hne hb
abbrev SupremumOfBoundedInfiniteUnion := exercise_P032L016

end Abbott.UnderstandingAnalysis.Chapter01
