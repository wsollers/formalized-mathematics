import Bruckner.ElementaryRealAnalysis.Chapter03.SummabilityMethodsWeights

/-! §3.9 exercises (PDF 219). For the comparison see MIT RES.18-015 (2024),
Lecture 4, *Comparing Summability Methods*, including Exercise 4.1. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset SummationMethods
open scoped Topology
noncomputable section

private theorem scaled_prefix_null {a : ℕ → ℝ} {A : ℝ} (ha : CesaroSum a A) :
    Tendsto (InitialArithmeticMean a) atTop (𝓝 0) := by
  change Tendsto (CesaroMean a) atTop (𝓝 A) at ha
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_two) tendsto_natCast_atTop_atTop
  have hl := (((tendsto_add_atTop_iff_nat 1).mpr ha).sub ha).add (ha.div_atTop ht)
  rw [sub_self, zero_add] at hl
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hl.congr fun n => ?_
  change InclusivePrefix (InclusivePrefix a) (n + 1) / (↑(n + 1) + 1) -
      InclusivePrefix (InclusivePrefix a) n / (↑n + 1) +
      InclusivePrefix (InclusivePrefix a) n / (↑n + 1) / (↑n + 2) =
      InclusivePrefix a (n + 1) / (↑(n + 1) + 1)
  have he : InclusivePrefix (InclusivePrefix a) (n + 1) =
      InclusivePrefix (InclusivePrefix a) n + InclusivePrefix a (n + 1) :=
    sum_range_succ (InclusivePrefix a) (n + 1)
  rw [he, Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = n + 2 by ring]
  have h1 : (↑n + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (↑n + 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

private theorem no_cesaro_of_large_prefix (a : ℕ → ℝ)
    (h : ∀ n : ℕ, ∃ k ≥ n, (k : ℝ) + 1 ≤ 3 * InclusivePrefix a k) :
    ¬ ∃ A, CesaroSum a A := by
  rintro ⟨A, ha⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((scaled_prefix_null ha).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)))
  obtain ⟨k, hk, hbig⟩ := h N
  have hs : InclusivePrefix a k / (↑k + 1) < 1 / 3 := hN k hk
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ↑k + 1)).mp hs
  linarith

theorem exercise_3_9_1 :
    ¬ ∃ A, CesaroSum (fun k => if k % 3 = 2 then -1 else 1) A := by
  let a (k : ℕ) : ℝ := if k % 3 = 2 then -1 else 1
  have hs (n : ℕ) : InclusivePrefix a (3 * n) = (n : ℝ) + 1 := by
    unfold InclusivePrefix p211_l28
    induction n with
    | zero => norm_num [a]
    | succ n ih =>
      rw [Nat.mul_succ, show 3 * n + 3 + 1 = (3 * n + 1) + 1 + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, sum_range_succ, ih]
      rw [show a (3 * n + 1) = 1 by unfold a; rw [if_neg (by omega)],
        show a (3 * n + 1 + 1) = -1 by unfold a; rw [if_pos (by omega)],
        show a (3 * n + 1 + 1 + 1) = 1 by unfold a; rw [if_neg (by omega)]]
      push_cast
      ring
  apply no_cesaro_of_large_prefix a
  intro n
  refine ⟨3 * n, by omega, ?_⟩
  rw [hs]
  push_cast
  linarith

abbrev RepeatedPlusPlusMinusHasNoCesaroSum := exercise_3_9_1

abbrev p219_l09 (k : ℕ) : ℝ := ((k : ℝ) + 1) * (-1 : ℝ) ^ k

abbrev AlternatingPositiveIntegers := p219_l09

theorem exercise_3_9_2 : ¬ ∃ A, CesaroSum AlternatingPositiveIntegers A := by
  have hs (n : ℕ) : InclusivePrefix AlternatingPositiveIntegers (2 * n) = (n : ℝ) + 1 := by
    unfold InclusivePrefix p211_l28
    induction n with
    | zero => norm_num [AlternatingPositiveIntegers, p219_l09]
    | succ n ih =>
      rw [Nat.mul_succ, show 2 * n + 2 + 1 = (2 * n + 1) + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, ih]
      have hsign : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      simp only [AlternatingPositiveIntegers, p219_l09, pow_succ, hsign]
      push_cast
      ring
  apply no_cesaro_of_large_prefix
  intro n
  refine ⟨2 * n, by omega, ?_⟩
  rw [hs]
  push_cast
  linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

abbrev AlternatingIntegersHaveNoCesaroSum := exercise_3_9_2

theorem exercise_3_9_3 : AbelSum AlternatingPositiveIntegers (1 / 4) := by
  apply (p215_l19 _ _).mpr
  refine ⟨fun x => 1 / (1 + x) ^ 2, ?_, ?_⟩
  · intro x hx
    have h := linearGeometric (x := -x) (by rw [norm_neg]; exact normInterior hx)
    rw [sub_neg_eq_add] at h
    have hs : HasSum (fun k => AlternatingPositiveIntegers k * x ^ k) (1 / (1 + x) ^ 2) := by
      apply h.congr_fun
      intro k
      unfold AlternatingPositiveIntegers p219_l09
      rw [mul_assoc, ← mul_pow, neg_one_mul]
    exact hs.tendsto_sum_nat
  · have ht : Tendsto (fun x : ℝ => 1 / (1 + x) ^ 2) (𝓝[<] 1) (𝓝 (1 / (1 + 1) ^ 2)) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.add fromLeft).pow 2) (by norm_num)
    rwa [show ((1 : ℝ) + 1) ^ 2 = 4 by norm_num] at ht

abbrev AlternatingIntegersAreAbelQuarter := exercise_3_9_3

private theorem nonnegative_abel {a : ℕ → ℝ} {A : ℝ} (h0 : ∀ i, 0 ≤ a i)
    (ha : AbelSum a A) : OrderedSum a A := by
  have hs : Summable a := by
    apply summable_of_sum_range_le (c := A) h0
    intro n
    have hl : Tendsto (fun x : ℝ => ∑ k ∈ range n, a k * x ^ k) (𝓝[<] 1)
        (𝓝 (∑ k ∈ range n, a k)) := by
      simpa only [one_pow, mul_one] using
        tendsto_finsetSum (range n) (fun k _ => (fromLeft.pow k).const_mul (a k))
    apply le_of_tendsto_of_tendsto hl ha.2
    filter_upwards [eventuallyInterior] with x hx
    exact (ha.1 x hx).sum_le_tsum _ fun i _ => mul_nonneg (h0 i) (pow_nonneg hx.1 i)
  have he : (∑' i, a i) = A :=
    tendsto_nhds_unique (theorem_3_58 hs.hasSum.tendsto_sum_nat).2 ha.2
  rw [← he]
  exact hs.hasSum.tendsto_sum_nat

theorem exercise_3_9_4 {a : ℕ → ℝ} (h0 : ∀ i, 0 ≤ a i) (hd : ¬ ∃ A, OrderedSum a A) :
    (¬ ∃ A, CesaroSum a A) ∧ (¬ ∃ A, AbelSum a A) := by
  have hn : ¬ ∃ A, AbelSum a A := fun ⟨A, ha⟩ => hd ⟨A, nonnegative_abel h0 ha⟩
  exact ⟨fun ⟨A, ha⟩ => hn ⟨A, cesaroToAbel ha⟩, hn⟩

abbrev NonnegativeDivergenceDefeatsBothMethods := @exercise_3_9_4

theorem exercise_3_9_5 :
    (∀ a A, CesaroSum a A → AbelSum a A) ∧
    (∀ a A B, CesaroSum a A → AbelSum a B → A = B) ∧
    ∃ a A, AbelSum a A ∧ ¬ ∃ B, CesaroSum a B := by
  exact ⟨fun _ _ h => cesaroToAbel h,
    fun _ _ _ h k => tendsto_nhds_unique (cesaroToAbel h).2 k.2,
    AlternatingPositiveIntegers, 1 / 4, exercise_3_9_3, exercise_3_9_2⟩

abbrev AbelStrictlyExtendsCesaro := exercise_3_9_5

private theorem prefix_mean_correction (a : ℕ → ℝ) (n : ℕ) :
    CesaroMean a n + InitialArithmeticMean (fun i => (i : ℝ) * a i) n =
      InclusivePrefix a n := by
  have hs (m : ℕ) : InclusivePrefix (InclusivePrefix a) m +
      InclusivePrefix (fun i => (i : ℝ) * a i) m = (↑m + 1) * InclusivePrefix a m := by
    induction m with
    | zero => simp [InclusivePrefix, p211_l28]
    | succ m ih =>
      have he (b : ℕ → ℝ) : InclusivePrefix b (m + 1) = InclusivePrefix b m + b (m + 1) :=
        sum_range_succ b (m + 1)
      rw [he (InclusivePrefix a), he (fun i => (i : ℝ) * a i), he a, Nat.cast_add, Nat.cast_one]
      rw [eq_sub_iff_add_eq.mpr ih]
      ring
  change InclusivePrefix (InclusivePrefix a) n / (↑n + 1) +
    InclusivePrefix (fun i => (i : ℝ) * a i) n / (↑n + 1) = _
  rw [← add_div, hs, mul_div_cancel_left₀ _ (by positivity)]

/-- A Tauberian implication recovers the ordinary limit from a generalized
sum with a side condition. Here the side condition kills the correction
between a prefix and its mean. -/
theorem exercise_3_9_6 {a : ℕ → ℝ} {A : ℝ} (ha : CesaroSum a A)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0)) : OrderedSum a A := by
  change Tendsto (CesaroMean a) atTop (𝓝 A) at ha
  have hl := ha.add (p214_l08 h)
  rw [add_zero] at hl
  exact (p143_l06 a A).mpr (hl.congr fun n => prefix_mean_correction a n)

abbrev TauberianConverseForCesaro := @exercise_3_9_6

/- Note 61 gives historical context only. The mathematical reference is
the Tauberian implication in the associated exercise. -/
abbrev note_61 := @exercise_3_9_6

abbrev TauberianTerminologyExample := @note_61

end
end Bruckner.ElementaryRealAnalysis.Chapter03
