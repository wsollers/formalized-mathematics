import Abbott.UnderstandingAnalysis.Chapter01.FunctionsAndLogic
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Compactness.Compact

/-! Exercises 1.2.1–1.2.6, with counterexamples for false assertions. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

theorem exercise_1_2_1_a : Irrational (Real.sqrt 3) ∧ Irrational (Real.sqrt 6) := by
  constructor <;> norm_num
abbrev SquareRootsThreeAndSixIrrational := exercise_1_2_1_a

/-- For four the reduced pair (2,1) solves the square equation, with odd denominator. -/
theorem exercise_1_2_1_b :
    Real.sqrt 4 = 2 ∧ ¬ Irrational (Real.sqrt 4) ∧
    (2 : ℚ) ^ 2 = 4 * (1 : ℚ) ^ 2 ∧ Nat.Coprime 2 1 ∧ ¬ Even (1 : ℤ) := by
  have hs : Real.sqrt 4 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_nonneg (4 : ℝ)]
  norm_num [hs]
abbrev SquareRootFourCounterexample := exercise_1_2_1_b

theorem exercise_1_2_2 (r : ℚ) : (2 : ℝ) ^ (r : ℝ) ≠ 3 := by
  intro h
  have hr : (0 : ℝ) < r := by
    by_contra! hr
    have hh := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) hr
    rw [h] at hh
    norm_num at hh
  have hn : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr)
  have hncast : ((r.num.toNat : ℕ) : ℝ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have hmul : (r : ℝ) * r.den = r.num := by
    rw [Rat.cast_def]
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    exact div_mul_cancel₀ _ hd
  have hp : (2 : ℝ) ^ r.num.toNat = (3 : ℝ) ^ r.den := by
    rw [← Real.rpow_natCast, hncast, ← hmul, Real.rpow_mul (by norm_num), h,
      Real.rpow_natCast]
  have heq : (2 : ℕ) ^ r.num.toNat = 3 ^ r.den := by exact_mod_cast hp
  have he : Even ((2 : ℕ) ^ r.num.toNat) :=
    Nat.even_pow.mpr ⟨by decide, by omega⟩
  have ho : Odd ((3 : ℕ) ^ r.den) := (by decide : Odd (3 : ℕ)).pow
  rw [heq] at he
  exact (Nat.not_even_iff_odd.mpr ho) he
abbrev NoRationalPowerOfTwoEqualsThree := exercise_1_2_2

theorem NaturalTailInfinite (n : ℕ+) : (NaturalTails n).Infinite := by
  have hi : Function.Injective (fun k : ℕ+ => n + k) := fun _ _ h => add_left_cancel h
  apply (Set.infinite_range_of_injective hi).mono
  rintro x ⟨k, rfl⟩
  change (n : ℕ) ≤ (n : ℕ) + (k : ℕ)
  omega

theorem exercise_1_2_3_a :
    (∀ n : ℕ+, (NaturalTails n).Infinite) ∧ Antitone NaturalTails ∧
    (⋂ n : ℕ+, NaturalTails n) = ∅ :=
  ⟨NaturalTailInfinite, fun _ _ h => example_P019L024 _ _ h, example_P019L058⟩
abbrev InfiniteNestedSetsCanHaveEmptyIntersection := exercise_1_2_3_a

theorem exercise_1_2_3_b (A : ℕ+ → Set ℝ) (hA : Antitone A)
    (hf : ∀ n, (A n).Finite) (hne : ∀ n, (A n).Nonempty) :
    (⋂ n, A n).Finite ∧ (⋂ n, A n).Nonempty := by
  constructor
  · exact (hf 1).subset (Set.iInter_subset A 1)
  · apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
    · intro i j
      exact ⟨max i j, hA (le_max_left _ _), hA (le_max_right _ _)⟩
    · exact hne
    · exact fun n => (hf n).isCompact
    · exact fun n => (hf n).isClosed
abbrev FiniteNestedNonemptySetsHaveNonemptyIntersection := exercise_1_2_3_b

theorem exercise_1_2_3_c :
    (∅ : Set ℝ) ∩ (∅ ∪ {0}) ≠ ((∅ : Set ℝ) ∩ ∅) ∪ {0} := by simp
abbrev IncorrectDistributionCounterexample := exercise_1_2_3_c

theorem exercise_1_2_3_d {α : Type*} (A B C : Set α) :
    A ∩ (B ∩ C) = (A ∩ B) ∩ C := (Set.inter_assoc A B C).symm
abbrev IntersectionAssociativity := @exercise_1_2_3_d

theorem exercise_1_2_3_e {α : Type*} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := Set.inter_union_distrib_left A B C
abbrev IntersectionDistributesOverUnion := @exercise_1_2_3_e

theorem exercise_1_2_4 : ∃ A : ℕ+ → Set ℕ+,
    (∀ n, (A n).Infinite) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (⋃ n, A n) = Set.univ := by
  let e : ℕ+ × ℕ+ ≃ ℕ+ := Equiv.prodEquivOfEquivNat Equiv.pnatEquivNat
  refine ⟨fun n => Set.range (fun k => e (n, k)), ?_, ?_, ?_⟩
  · intro n
    apply Set.infinite_range_of_injective
    intro a b h
    exact congrArg Prod.snd (e.injective h)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    exact hij (congrArg Prod.fst (e.injective (ha.trans hb.symm)))
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨⟨i, j⟩, h⟩ := e.surjective x
    exact Set.mem_iUnion.mpr ⟨i, ⟨j, h⟩⟩
abbrev InfinitePartitionOfPositiveNaturals := exercise_1_2_4

theorem exercise_1_2_5_a (A B : Set ℝ) : (A ∩ B)ᶜ ⊆ Aᶜ ∪ Bᶜ := by
  rw [Set.compl_inter]
abbrev DeMorganIntersectionForward := exercise_1_2_5_a

theorem exercise_1_2_5_b (A B : Set ℝ) :
    Aᶜ ∪ Bᶜ ⊆ (A ∩ B)ᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  simp only [Set.compl_inter, subset_refl, and_self]
abbrev DeMorganIntersectionReverseAndEquality := exercise_1_2_5_b

theorem exercise_1_2_5_c (A B : Set ℝ) :
    (A ∪ B)ᶜ ⊆ Aᶜ ∩ Bᶜ ∧ Aᶜ ∩ Bᶜ ⊆ (A ∪ B)ᶜ ∧ (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  simp only [Set.compl_union, subset_refl, and_self]
abbrev DeMorganUnionBothInclusions := exercise_1_2_5_c

theorem exercise_1_2_6_a (a b : ℝ)
    (h : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) : |a + b| = |a| + |b| := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]
    ring
abbrev TriangleEqualityForSameSign := exercise_1_2_6_a

theorem exercise_1_2_6_b (a b : ℝ) :
    (a + b) ^ 2 ≤ (|a| + |b|) ^ 2 ∧ |a + b| ≤ |a| + |b| := by
  have hm : a * b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self _
  have hs : (a + b) ^ 2 ≤ (|a| + |b|) ^ 2 := by
    nlinarith [sq_abs a, sq_abs b]
  refine ⟨hs, ?_⟩
  nlinarith [sq_abs (a + b), abs_nonneg (a + b), abs_nonneg a, abs_nonneg b]
abbrev TriangleInequalityBySquaring := exercise_1_2_6_b

theorem exercise_1_2_6_c (a b c d : ℝ) :
    |a - b| ≤ |a - c| + |c - d| + |d - b| := by
  have h₁ := theorem_P021L032 a b c
  have h₂ := theorem_P021L032 c b d
  linarith
abbrev TriangleInequalityThroughTwoPoints := exercise_1_2_6_c

theorem exercise_1_2_6_d (a b : ℝ) : abs (|a| - |b|) ≤ |a - b| :=
  abs_abs_sub_abs_le_abs_sub a b
abbrev ReverseTriangleInequality := exercise_1_2_6_d

end Abbott.UnderstandingAnalysis.Chapter01
