import Bruckner.ElementaryRealAnalysis.Chapter02.Convergence
import Mathlib.Order.Interval.Finset.Basic

/-!
# §2.4 · Exercises (PDF 67–69) and Notes 16–17

The sum identities use a count of terms, allowing zero. The sequence of
partial sums used in the exercises begins with a count of one.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

theorem exercise_2_4_1 :
    Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
  apply (definition_2_6 _ _).mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  rw [sub_zero, abs_of_pos (by positivity), one_div_lt (by positivity) he]
  linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]

abbrev ReciprocalLimitByEpsilon := exercise_2_4_1

theorem exercise_2_4_2 :
    Tendsto (fun n : ℕ => (2 * (n + 1 : ℝ) + 3) / (3 * (n + 1 : ℝ) + 4))
      atTop (𝓝 (2 / 3)) := by
  apply (definition_2_6 _ _).mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have h : (2 * (n + 1 : ℝ) + 3) / (3 * (n + 1 : ℝ) + 4) - 2 / 3 =
      1 / (9 * (n + 1 : ℝ) + 12) := by field_simp <;> ring
  rw [h, abs_of_pos (by positivity), one_div_lt (by positivity) he]
  linarith [show (N : ℝ) ≤ n by exact_mod_cast hn, show (0 : ℝ) ≤ n by positivity]

abbrev LinearQuotientLimitByEpsilon := exercise_2_4_2

theorem exercise_2_4_3 (s : ℕ → ℝ) (L : ℝ) :
    Tendsto s atTop (𝓝 L) ↔ Tendsto (fun n => s n - L) atTop (𝓝 0) := by
  simp only [definition_2_6, sub_zero]

abbrev SubtractTheProposedLimit := exercise_2_4_3

theorem exercise_2_4_4 (s : ℕ → ℝ) (L : ℝ) :
    Tendsto s atTop (𝓝 L) ↔ Tendsto (fun n => -s n) atTop (𝓝 (-L)) := by
  exact ⟨fun h => h.neg, fun h => by simpa only [neg_neg] using h.neg⟩

abbrev NegateTheSequenceAndLimit := exercise_2_4_4

theorem exercise_2_4_5 (s : ℕ → ℝ) (L : ℝ) :
    Tendsto s atTop (𝓝 L) ↔
      ∀ m : ℕ, 0 < m → ∃ N : ℝ, ∀ n : ℕ, N ≤ (n : ℝ) + 1 → |s n - L| < 1 / m := by
  rw [definition_2_6]
  constructor
  · intro h m hm
    obtain ⟨K, hK⟩ := h (1 / m) (by positivity)
    refine ⟨(K : ℝ) + 1, ?_⟩
    intro n hn
    exact hK n (by exact_mod_cast (show (K : ℝ) ≤ n by linarith))
  · intro h ε he
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
    obtain ⟨N, hN⟩ := h (m + 1) (Nat.succ_pos _)
    obtain ⟨K, hK⟩ := exists_nat_gt N
    refine ⟨K, ?_⟩
    intro n hn
    have h' := hN n (by linarith [show (K : ℝ) ≤ n by exact_mod_cast hn])
    rw [Nat.cast_add, Nat.cast_one] at h'
    exact h'.trans hm

abbrev ReciprocalTestsWithRealCutoffs := exercise_2_4_5

theorem note_2_4_6 (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = n * (n + 1 : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

abbrev SumOfFirstCountingNumbers := note_2_4_6

theorem exercise_2_4_6 :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1)) / (n + 1 : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  apply (definition_2_6 _ _).mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  rw [note_2_4_6, Nat.cast_add, Nat.cast_one]
  have h : (n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2 / (n + 1 : ℝ) ^ 2 - 1 / 2 =
      1 / (2 * (n + 1 : ℝ)) := by field_simp <;> ring
  rw [h, abs_of_pos (by positivity), one_div_lt (by positivity) he]
  linarith [show (N : ℝ) ≤ n by exact_mod_cast hn, show (0 : ℝ) ≤ n by positivity]

abbrev NormalizedCountingSumByEpsilon := exercise_2_4_6

theorem note_2_4_7 (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2) =
      n * (n + 1 : ℝ) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

abbrev SumOfFirstCountingSquares := note_2_4_7

theorem exercise_2_4_7 :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ 2) /
      (n + 1 : ℝ) ^ 3) atTop (𝓝 (1 / 3)) := by
  have h : Tendsto (fun n : ℕ =>
      (1 + 1 / (n + 1 : ℝ)) * (2 + 1 / (n + 1 : ℝ)) / 6) atTop (𝓝 (1 / 3)) := by
    have ht := (((tendsto_const_nhds (x := (1 : ℝ))).add exercise_2_4_1).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add exercise_2_4_1)).div_const 6
    rw [show (1 + 0 : ℝ) * (2 + 0) / 6 = 1 / 3 by norm_num] at ht
    exact ht
  apply h.congr
  intro n
  rw [note_2_4_7, Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

abbrev NormalizedSumOfSquares := exercise_2_4_7

theorem exercise_2_4_8 (s : ℕ → ℝ) (hs : p064_l26 s) :
    p064_l26 (fun n => 2 * s n) := by
  obtain ⟨L, h⟩ := hs
  exact ⟨2 * L, h.const_mul 2⟩

abbrev DoublingPreservesConvergence := exercise_2_4_8

theorem exercise_2_4_9 : p064_l26_divergent (fun n : ℕ => (n : ℝ) + 1) := by
  rintro ⟨L, h⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop ht L h

abbrev CountingSequenceHasNoFiniteLimit := exercise_2_4_9

theorem exercise_2_4_10 : p064_l26_divergent (fun n : ℕ => (-1 : ℝ) ^ (n + 1)) := by
  rintro ⟨L, h⟩
  obtain ⟨N, hN⟩ := (definition_2_6 _ _).mp h 1 zero_lt_one
  have h₁ := hN (2 * N) (by omega)
  have h₂ := hN (2 * N + 1) (by omega)
  rw [pow_succ, pow_mul] at h₁
  rw [pow_succ, pow_succ, pow_mul] at h₂
  norm_num [abs_lt] at h₁ h₂
  linarith

abbrev AlternatingSignsHaveNoFiniteLimit := exercise_2_4_10

theorem exercise_2_4_11_a (ε : ℝ) :
    (∃ N : ℕ, ∀ n ≥ N, |(-1 : ℝ) ^ (n + 1) - 1| < ε) ↔ 2 < ε := by
  constructor
  · rintro ⟨N, hN⟩
    have h := hN (2 * N) (by omega)
    rw [pow_succ, pow_mul] at h
    norm_num at h
    exact h
  · intro h
    refine ⟨0, fun n _ => ?_⟩
    apply lt_of_le_of_lt _ h
    exact (abs_sub _ _).trans (by norm_num [abs_neg_one_pow])

abbrev AlternatingToleranceAroundOne := exercise_2_4_11_a

theorem exercise_2_4_11_b (ε : ℝ) :
    (∃ N : ℕ, ∀ n ≥ N, |(-1 : ℝ) ^ (n + 1) - 0| < ε) ↔ 1 < ε := by
  simp only [sub_zero, abs_neg_one_pow]
  exact ⟨fun ⟨N, h⟩ => h N le_rfl, fun h => ⟨0, fun _ _ => h⟩⟩

abbrev AlternatingToleranceAroundZero := exercise_2_4_11_b

theorem exercise_2_4_12 (s : ℕ → ℝ) (hint : ∀ n, ∃ z : ℤ, s n = z) :
    p064_l26 s ↔ ∃ z : ℤ, ∃ N : ℕ, ∀ n ≥ N, s n = z := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨N, hN⟩ := (definition_2_6 _ _).mp h (1 / 2) (by norm_num)
    obtain ⟨z, hz⟩ := hint N
    refine ⟨z, N, ?_⟩
    intro n hn
    obtain ⟨w, hw⟩ := hint n
    have h₁ := abs_lt.mp (hN N le_rfl)
    have h₂ := abs_lt.mp (hN n hn)
    have hwz : w < z + 1 := by
      exact_mod_cast (show (w : ℝ) < z + 1 by linarith)
    have hzw : z < w + 1 := by
      exact_mod_cast (show (z : ℝ) < w + 1 by linarith)
    rw [hw, show w = z by omega]
  · rintro ⟨z, N, h⟩
    exact ⟨z, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (h n hn).symm⟩)⟩

abbrev IntegralSequenceEventuallyConstantIffConvergent := exercise_2_4_12

theorem exercise_2_4_13 (s : ℕ → ℝ) (M : ℕ) :
    p064_l26 s ↔ p064_l26 (fun n => s (M + n)) := by
  unfold p064_l26
  apply exists_congr
  intro L
  simpa only [Nat.add_comm M] using
    (tendsto_add_atTop_iff_nat (f := s) (l := 𝓝 L) M).symm

abbrev DiscardingFinitePrefixPreservesConvergence := exercise_2_4_13

theorem exercise_2_4_14 (s : ℕ → ℝ) (L : ℝ) :
    ¬ Tendsto s atTop (𝓝 L) ↔ ∃ c : ℝ, 0 < c ∧ {n | c < |s n - L|}.Infinite := by
  rw [definition_2_6]
  constructor
  · intro h
    obtain ⟨ε, he⟩ := not_forall.mp h
    have he' : 0 < ε := by
      by_contra hε
      exact he fun hpos => (hε hpos).elim
    refine ⟨ε / 2, half_pos he', Set.infinite_iff_exists_gt.mpr ?_⟩
    intro N
    by_contra hN
    apply he
    intro _
    refine ⟨N + 1, ?_⟩
    intro n hn
    have hle : |s n - L| ≤ ε / 2 :=
      le_of_not_gt fun hgt => hN ⟨n, hgt, hn⟩
    exact hle.trans_lt (half_lt_self he')
  · rintro ⟨c, hc, hi⟩ hs
    obtain ⟨N, hN⟩ := hs c hc
    obtain ⟨n, hn, hn'⟩ := hi.exists_gt N
    exact (hN n hn'.le).not_ge (le_of_lt hn)

abbrev InfinitelyManyStrictDeviations := exercise_2_4_14

theorem exercise_2_4_15 (s : ℕ → ℝ) (_hpos : ∀ n, 0 < s n)
    (hs : Tendsto s atTop (𝓝 0)) : Tendsto (fun n => √(s n)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using hs.sqrt

abbrev SquareRootsAtZero := exercise_2_4_15

theorem exercise_2_4_16 (s : ℕ → ℝ) (L : ℝ) (_hpos : ∀ n, 0 < s n)
    (_hL : 0 < L) (hs : Tendsto s atTop (𝓝 L)) :
    Tendsto (fun n => √(s n)) atTop (𝓝 (√L)) := by
  exact hs.sqrt

abbrev SquareRootsAtPositiveLimit := exercise_2_4_16

end Bruckner.ElementaryRealAnalysis.Chapter02
