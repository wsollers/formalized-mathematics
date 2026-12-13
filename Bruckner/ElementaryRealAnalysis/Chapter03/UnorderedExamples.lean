import Bruckner.ElementaryRealAnalysis.Chapter03.Unordered
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §3.3 · Integer, natural and double sums

In Example 3.3, use only finite sums until the final application of
Definition 3.2. The weight at `i : ℤ` is written `(1/2) ^ i.natAbs`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem p136_l04 (n : ℕ) :
    (∑ i ∈ Icc (-(n : ℤ)) n, (1 / 2 : ℝ) ^ i.natAbs) =
      1 + 2 * ∑ j ∈ range n, (1 / 2 : ℝ) ^ (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Icc (-(n.succ : ℤ)) n.succ =
        insert (-(n.succ : ℤ)) (insert (n.succ : ℤ) (Icc (-(n : ℤ)) n)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.succ_eq_add_one]
    ring

abbrev SymmetricDyadicSumByPairing := p136_l04

theorem p136_l10 (n : ℕ) :
    (∑ i ∈ Icc (-(n : ℤ)) n, (1 / 2 : ℝ) ^ i.natAbs) =
      3 - 2 * (1 / 2 : ℝ) ^ n := by
  have h : (∑ j ∈ range n, (1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [p136_l04, h]
  ring

abbrev SymmetricDyadicClosedForm := p136_l10

theorem p136_l29 (n : ℕ) :
    |(∑ i ∈ Icc (-(n : ℤ)) n, (1 / 2 : ℝ) ^ i.natAbs) - 3| =
      2 * (1 / 2 : ℝ) ^ n := by
  rw [p136_l10, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

abbrev SymmetricDyadicExactError := p136_l29

theorem p136_l30 (n : ℕ) (K : Finset ℤ) (hK : Disjoint K (Icc (-(n : ℤ)) n)) :
    (∑ i ∈ K, (1 / 2 : ℝ) ^ i.natAbs) < 2 * (1 / 2 : ℝ) ^ n := by
  have ht : Tendsto (fun m : ℕ => Icc (-(m : ℤ)) m) atTop atTop := Finset.tendsto_Icc_neg
  obtain ⟨m, hm⟩ := (ht.eventually (eventually_ge_atTop (K ∪ Icc (-(n : ℤ)) n))).exists
  have hle : (∑ i ∈ K ∪ Icc (-(n : ℤ)) n, (1 / 2 : ℝ) ^ i.natAbs) ≤
      ∑ i ∈ Icc (-(m : ℤ)) m, (1 / 2 : ℝ) ^ i.natAbs :=
    sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)
  rw [sum_union hK, p136_l10, p136_l10] at hle
  linarith [show 0 < (1 / 2 : ℝ) ^ m by positivity]

abbrev FiniteDyadicTailStrictBound := p136_l30

/-- With radius one and one extra positive index, the added term
reduces the error rather than increasing it. -/
theorem p136_l36_counterexample :
    ∃ I J : Finset ℤ, I = Icc (-1 : ℤ) 1 ∧ I ⊆ J ∧
      |(∑ i ∈ J, (1 / 2 : ℝ) ^ i.natAbs) - 3| ≠
        |(∑ i ∈ I, (1 / 2 : ℝ) ^ i.natAbs) - 3| +
          ∑ i ∈ J \ I, (1 / 2 : ℝ) ^ i.natAbs := by
  let I := Icc (-1 : ℤ) 1
  let J : Finset ℤ := insert 2 I
  have h : J \ I = {2} := by
    ext i
    simp only [J, I, mem_sdiff, mem_Icc, mem_insert, mem_singleton]
    omega
  have hs : (∑ i ∈ I, (1 / 2 : ℝ) ^ i.natAbs) = 2 := by
    have h1 := p136_l10 1
    norm_num at h1
    exact h1
  refine ⟨I, J, rfl, subset_insert _ _, ?_⟩
  rw [h, sum_singleton]
  dsimp only [J]
  rw [sum_insert (by norm_num [I]), hs, show (2 : ℤ).natAbs = 2 by decide]
  norm_num

abbrev DyadicErrorEqualityFails := p136_l36_counterexample

theorem p136_l36_corrected (n : ℕ) (J : Finset ℤ) (hJ : Icc (-(n : ℤ)) n ⊆ J) :
    |(∑ i ∈ J, (1 / 2 : ℝ) ^ i.natAbs) - 3| ≤
      |(∑ i ∈ Icc (-(n : ℤ)) n, (1 / 2 : ℝ) ^ i.natAbs) - 3| +
        ∑ i ∈ J \ Icc (-(n : ℤ)) n, (1 / 2 : ℝ) ^ i.natAbs := by
  rw [← sum_sdiff hJ, add_sub_assoc, add_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  exact (abs_of_nonneg (sum_nonneg fun _ _ => by positivity)).le

abbrev DyadicErrorTriangleBound := p136_l36_corrected

theorem example_3_3 : HasSum (fun i : ℤ => (1 / 2 : ℝ) ^ i.natAbs) 3 := by
  apply (p135_l20 _ _).mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨Icc (-(n : ℤ)) n, fun J hJ => ?_⟩
  apply lt_of_le_of_lt (p136_l36_corrected n J hJ)
  have htail := p136_l30 n (J \ Icc (-(n : ℤ)) n) sdiff_disjoint
  rw [p136_l29]
  linarith

abbrev DyadicUnorderedIntegerSum := example_3_3

theorem note_43 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  exact hasSum_geometric_two

abbrev UnorderedHalvingSumWithInitialOne := note_43

theorem exercise_3_3_9 : HasSum (fun n : ℕ => 1 / (2 : ℝ) ^ (n + 1)) 1 := by
  have h : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr
    simpa only [sum_range_one, pow_zero, one_add_one_eq_two] using note_43
  simpa only [div_pow, one_pow] using h

abbrev UnorderedHalvingSumFromOne := exercise_3_3_9

theorem exercise_3_3_10_a : ¬ Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
  exact mt (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp
    Real.not_summable_one_div_natCast

abbrev UnorderedHarmonicDivergence := exercise_3_3_10_a

/-- The selected indices are actual positive denominators, not offsets. -/
theorem exercise_3_3_10_b :
    ∃ J : Set ℕ, J ⊆ Set.Ioi 0 ∧ J.Infinite ∧ HasSum (fun j : J => 1 / (j.val : ℝ)) 1 := by
  let f : ℕ → ℕ := fun n => 2 ^ (n + 1)
  have hi : Function.Injective f := by
    intro n m h
    exact Nat.succ.inj ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective h)
  refine ⟨Set.range f, ?_, Set.infinite_range_of_injective hi, ?_⟩
  · rintro _ ⟨n, rfl⟩
    show 0 < (2 : ℕ) ^ (n + 1)
    positivity
  · apply (hi.hasSum_range_iff (f := fun j : ℕ => 1 / (j : ℝ))).mpr
    simpa [Function.comp_def, f] using exercise_3_3_9

abbrev InfiniteDyadicHarmonicSubsum := exercise_3_3_10_b

abbrev note_45 (a : ℕ → ℕ → ℝ) (x : ℝ) : Prop :=
  HasSum (fun p : ℕ × ℕ => a p.1 p.2) x

abbrev UnorderedDoubleSum := note_45

theorem exercise_3_3_12_a :
    HasSum (fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ ((p.1 + 1) + (p.2 + 1))) 1 := by
  have h := (exercise_3_3_6_c exercise_3_3_9 exercise_3_3_9).1
  rw [one_mul] at h
  apply h.congr_fun
  intro p
  rw [pow_add, div_pow, div_pow, one_pow, one_pow]

abbrev DyadicUnorderedDoubleSum := exercise_3_3_12_a

theorem exercise_3_3_12_b :
    Tendsto (fun n : ℕ =>
      ∑ p ∈ range (n + 1) ×ˢ range (n + 1), (1 / 2 : ℝ) ^ ((p.1 + 1) + (p.2 + 1)))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => range (n + 1)) atTop atTop :=
    tendsto_finset_range.comp (tendsto_add_atTop_nat 1)
  have hp : Tendsto (fun n : ℕ => (range (n + 1), range (n + 1))) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact ht.prodMk ht
  exact exercise_3_3_12_a.comp (tendsto_finsetProd_atTop.comp hp)

abbrev DyadicSquarePrefixLimit := exercise_3_3_12_b

end Bruckner.ElementaryRealAnalysis.Chapter03
