import Bruckner.ElementaryRealAnalysis.Chapter02.Boundedness
import Bruckner.ElementaryRealAnalysis.Chapter02.Divergence
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# §2.6 · Exercises (PDF 73–74) and Note 19

The counterexamples involving reciprocals are everywhere positive.
The numerical experiment uses certified intervals at three large counts
and separates the evidence of a finite prefix from an infinite-time claim.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

private theorem unboundedReciprocalPair :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ ¬ p071_l27 s ∧ ¬ p071_l27 (fun n => 1 / s n) := by
  let s (n : ℕ) := if n % 2 = 0 then (n : ℝ) + 1 else 1 / ((n : ℝ) + 1)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro n
    unfold s
    split <;> positivity
  · intro h
    obtain ⟨M, hM⟩ := (p071_l28 _).mp h
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle := (le_abs_self _).trans (hM (2 * n))
    simp only [s, if_pos (show (2 * n) % 2 = 0 by omega), Nat.cast_mul, Nat.cast_ofNat] at hle
    linarith [show (0 : ℝ) ≤ n by positivity]
  · intro h
    obtain ⟨M, hM⟩ := (p071_l28 _).mp h
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle := (le_abs_self _).trans (hM (2 * n + 1))
    simp only [s, if_neg (show (2 * n + 1) % 2 ≠ 0 by omega), one_div, inv_inv,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hle
    linarith [show (0 : ℝ) ≤ n by positivity]

theorem exercise_2_6_1_a :
    ∃ s : ℕ → ℝ, ¬ p071_l27 s ∧ ¬ (Tendsto s atTop atTop ∨ Tendsto s atTop atBot) := by
  obtain ⟨s, hpos, hs, ht⟩ := unboundedReciprocalPair
  refine ⟨s, hs, ?_⟩
  rintro (h | h)
  · apply ht
    exact theorem_2_11 _ ⟨0, by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h⟩
  · obtain ⟨N, hN⟩ := (exercise_2_5_1 _).mp h 0
    exact (hpos N).not_ge (hN N le_rfl)

abbrev UnboundedWithNeitherInfiniteLimit := exercise_2_6_1_a

theorem exercise_2_6_1_b :
    ∃ s : ℕ → ℝ, ¬ p071_l27 s ∧ ¬ Tendsto (fun n => |s n|) atTop atTop := by
  obtain ⟨s, hpos, hs, ht⟩ := unboundedReciprocalPair
  refine ⟨s, hs, fun h => ht ?_⟩
  have h' : Tendsto s atTop atTop := h.congr fun n => abs_of_pos (hpos n)
  exact theorem_2_11 _ ⟨0, by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h'⟩

abbrev UnboundedWithoutAbsoluteGrowth := exercise_2_6_1_b

theorem exercise_2_6_1_c (s t : ℕ → ℝ) (hs : p071_l27 s) (ht : p071_l27 t) :
    p071_l27 (fun n => s n + t n) := by
  obtain ⟨M, hM⟩ := (p071_l28 _).mp hs
  obtain ⟨N, hN⟩ := (p071_l28 _).mp ht
  exact (p071_l28 _).mpr ⟨M + N, fun n => (abs_add_le _ _).trans (add_le_add (hM n) (hN n))⟩

abbrev SumOfBoundedSequences := exercise_2_6_1_c

theorem exercise_2_6_1_d :
    ∃ s t : ℕ → ℝ, ¬ p071_l27 s ∧ ¬ p071_l27 t ∧ p071_l27 (fun n => s n + t n) := by
  obtain ⟨s, hs, _⟩ := exercise_2_6_1_a
  refine ⟨s, fun n => -s n, hs, ?_, ?_⟩
  · simpa only [p071_l28, abs_neg] using hs
  · exact (p071_l28 _).mpr ⟨0, fun n => by simp⟩

abbrev UnboundedSummandsCanCancel := exercise_2_6_1_d

theorem exercise_2_6_1_e (s t : ℕ → ℝ) (hs : p071_l27 s) (ht : p071_l27 t) :
    p071_l27 (fun n => s n * t n) := by
  obtain ⟨M, hM⟩ := (p071_l28 _).mp hs
  obtain ⟨N, hN⟩ := (p071_l28 _).mp ht
  refine (p071_l28 _).mpr ⟨M * N, fun n => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM n) (hN n) (abs_nonneg _) ((abs_nonneg _).trans (hM n))

abbrev ProductOfBoundedSequences := exercise_2_6_1_e

theorem exercise_2_6_1_f :
    ∃ s t : ℕ → ℝ, ¬ p071_l27 s ∧ ¬ p071_l27 t ∧ p071_l27 (fun n => s n * t n) := by
  obtain ⟨s, hpos, hs, ht⟩ := unboundedReciprocalPair
  refine ⟨s, fun n => 1 / s n, hs, ht, (p071_l28 _).mpr ⟨1, fun n => ?_⟩⟩
  simp [one_div, (hpos n).ne']

abbrev UnboundedFactorsCanHaveConstantProduct := exercise_2_6_1_f

theorem exercise_2_6_1_g :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ p071_l27 s ∧ ¬ p071_l27 (fun n => 1 / s n) := by
  refine ⟨fun n => 1 / ((n : ℝ) + 1), fun _ => by positivity,
    theorem_2_11 _ ⟨0, exercise_2_4_1⟩, ?_⟩
  intro h
  obtain ⟨M, hM⟩ := (p071_l28 _).mp h
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle := (le_abs_self _).trans (hM n)
  simp only [one_div, inv_inv] at hle
  linarith

abbrev BoundedPositiveTermsWithUnboundedReciprocals := exercise_2_6_1_g

theorem exercise_2_6_1_h :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ ¬ p071_l27 s ∧ ¬ p071_l27 (fun n => 1 / s n) := by
  exact unboundedReciprocalPair

abbrev BothTermsAndReciprocalsCanBeUnbounded := exercise_2_6_1_h

theorem exercise_2_6_2 (s : ℕ → ℝ) (hs : p071_l27 s) :
    Tendsto (fun n => s n / (n + 1 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (p071_l28 _).mp hs
  exact tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall fun n => (abs_le.mp (hM n)).1)
    (Eventually.of_forall fun n => (abs_le.mp (hM n)).2)
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

abbrev BoundedTermsOverTheirPositionsVanish := exercise_2_6_2

theorem exercise_2_6_3 : ¬ (∀ s : ℕ → ℝ, p071_l27 s → p064_l26 s) := by
  obtain ⟨s, hs, h⟩ := p073_l53.2
  exact fun H => h (H s hs)

abbrev ConverseOfSequenceBoundednessIsFalse := exercise_2_6_3

theorem exercise_2_6_4 (s : ℕ → ℝ) : ¬ p071_l27 s → ¬ p064_l26 s := by
  exact p072_l19 s

abbrev ContrapositiveOfSequenceBoundedness := exercise_2_6_4

theorem exercise_2_6_5 (s : ℕ → ℝ) (L : ℝ) (hpos : ∀ n, 0 < s n)
    (hL : 0 < L) (h : Tendsto s atTop (𝓝 L)) : ∃ c : ℝ, 0 < c ∧ ∀ n, c < s n := by
  obtain ⟨N, hN⟩ := (definition_2_6 _ _).mp h (L / 2) (half_pos hL)
  obtain ⟨m, _, hm⟩ := (Finset.range (N + 1)).exists_min_image s
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨min (L / 2) (s m / 2), lt_min (half_pos hL) (half_pos (hpos m)), ?_⟩
  intro n
  rcases le_or_gt N n with hn | hn
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [(abs_lt.mp (hN n hn)).1])
  · exact (min_le_right _ _).trans_lt
      ((half_lt_self (hpos m)).trans_le (hm n (Finset.mem_range.mpr (by omega))))

abbrev PositiveSequenceWithPositiveLimitIsSeparatedFromZero := exercise_2_6_5

private theorem harmonicSample (k : ℕ) (hk : 6 ≤ 2 ^ k) :
    1 / 2 + k * Real.log 2 < (harmonic (2 ^ k) : ℝ) ∧
    (harmonic (2 ^ k) : ℝ) < 2 / 3 + k * Real.log 2 := by
  have h₁ := Real.one_half_lt_eulerMascheroniConstant.trans
    (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (2 ^ k))
  have h₂ := (Real.strictAnti_eulerMascheroniSeq'.antitone hk).trans_lt
    Real.eulerMascheroniSeq'_six_lt_two_thirds
  have hn : (2 : ℕ) ^ k ≠ 0 := by positivity
  simp only [Real.eulerMascheroniSeq', if_neg hn, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] at h₁ h₂
  constructor <;> linarith

theorem exercise_2_6_6_a :
    (harmonic (2 ^ 10) : ℝ) ∈ Set.Ioo 7.43 7.60 ∧
    (harmonic (2 ^ 20) : ℝ) ∈ Set.Ioo 14.36 14.53 ∧
    (harmonic (2 ^ 30) : ℝ) ∈ Set.Ioo 21.29 21.47 := by
  have h₁ := harmonicSample 10 (by norm_num)
  have h₂ := harmonicSample 20 (by norm_num)
  have h₃ := harmonicSample 30 (by norm_num)
  simp only [Nat.cast_ofNat] at h₁ h₂ h₃
  simp only [Set.mem_Ioo]
  constructor
  · constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  · constructor <;> constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

abbrev LargeHarmonicSamples := exercise_2_6_6_a

theorem exercise_2_6_6_b (N : ℕ) :
    ∃ s : ℕ → ℝ, (∀ n < N, s n = (harmonic (n + 1) : ℝ)) ∧ p071_l27 s ∧
      p064_l26 s ∧ ¬ p071_l27 (fun n => (harmonic (n + 1) : ℝ)) ∧
      p064_l26_divergent (fun n => (harmonic (n + 1) : ℝ)) := by
  let s (n : ℕ) : ℝ := harmonic (min n N + 1)
  have hs : p064_l26 s := by
    refine ⟨(harmonic (N + 1) : ℝ), tendsto_const_nhds.congr' ?_⟩
    exact eventually_atTop.mpr ⟨N, fun n hn => by simp only [s, min_eq_right hn]⟩
  exact ⟨s, fun n hn => by simp only [s, min_eq_left hn.le],
    theorem_2_11 _ hs, hs, example_2_12⟩

abbrev FiniteHarmonicDataCannotForceDivergence := exercise_2_6_6_b

end Bruckner.ElementaryRealAnalysis.Chapter02
