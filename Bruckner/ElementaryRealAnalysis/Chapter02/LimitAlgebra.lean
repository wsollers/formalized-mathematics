import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # §2.7 · Arithmetic with real limits (PDF 74–82)

For an explicitly indexed formula the position corresponding to `n : ℕ` is `n + 1`.
The condition on every denominator in Theorem 2.17 concerns the domain of ordinary
division; the condition on the limit concerns convergence. See Exercise 2.7.6.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

theorem p074_l25 (s t : ℕ → ℝ) (n : ℕ) (ht : t n ≠ 0) :
    (s + t) n = s n + t n ∧ (s - t) n = s n - t n ∧
    (s * t) n = s n * t n ∧ (s / t) n * t n = s n := by
  exact ⟨rfl, rfl, rfl, div_mul_cancel₀ _ ht⟩

abbrev PointwiseSequenceArithmetic := p074_l25

theorem theorem_2_14 (s : ℕ → ℝ) (S C : ℝ) (hs : Tendsto s atTop (𝓝 S)) :
    Tendsto (fun n => C * s n) atTop (𝓝 (C * S)) := by
  exact hs.const_mul C

abbrev LimitOfConstantMultiple := theorem_2_14

theorem p076_l05 (x S C : ℝ) : |C * x - C * S| = |C| * |x - S| := by
  rw [← mul_sub, abs_mul]

abbrev ErrorOfConstantMultiple := p076_l05

theorem theorem_2_15 (s t : ℕ → ℝ) (S T : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n => s n + t n) atTop (𝓝 (S + T)) ∧
    Tendsto (fun n => s n - t n) atTop (𝓝 (S - T)) := by
  exact ⟨hs.add ht, hs.sub ht⟩

abbrev LimitsOfSumAndDifference := theorem_2_15

theorem p077_l05 (x y S T : ℝ) :
    |(x + y) - (S + T)| ≤ |x - S| + |y - T| := by
  rw [show x + y - (S + T) = (x - S) + (y - T) by ring]
  exact abs_add_le _ _

abbrev SumErrorBound := p077_l05

theorem theorem_2_16 (s t : ℕ → ℝ) (S T : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n => s n * t n) atTop (𝓝 (S * T)) := by
  exact hs.mul ht

abbrev LimitOfProduct := theorem_2_16

theorem p078_l06 (x y S T : ℝ) :
    |x * y - S * T| ≤ |x| * |y - T| + |T| * |x - S| := by
  rw [show x * y - S * T = x * (y - T) + T * (x - S) by ring,
    ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

abbrev ProductErrorBound := p078_l06

theorem p078_l13 (x y S T M ε : ℝ) (hM : 0 < M) (hx : |x| ≤ M)
    (h₁ : |x - S| < ε / (2 * |T| + 1)) (h₂ : |y - T| < ε / (2 * M)) :
    |x * y - S * T| < ε := by
  have h₃ := (lt_div_iff₀ (show 0 < 2 * |T| + 1 by positivity)).mp h₁
  have h₄ := (lt_div_iff₀ (show 0 < 2 * M by positivity)).mp h₂
  apply lt_of_le_of_lt (p078_l06 x y S T)
  linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (y - T)), abs_nonneg (x - S)]

abbrev ProductToleranceWithBoundedFactor := p078_l13

theorem p079_l18 (t : ℕ → ℝ) (T : ℝ) (ht : Tendsto t atTop (𝓝 T))
    (_hevery : ∀ n, t n ≠ 0) (hT : T ≠ 0) :
    Tendsto (fun n => 1 / t n) atTop (𝓝 (1 / T)) := by
  exact (tendsto_const_nhds (x := (1 : ℝ))).div ht hT

abbrev LimitOfReciprocal := p079_l18

theorem p079_l45 (y T : ℝ) (hy : y ≠ 0) (hT : T ≠ 0) :
    |1 / y - 1 / T| = |y - T| / (|y| * |T|) := by
  rw [show 1 / y - 1 / T = (T - y) / (y * T) by field_simp <;> ring,
    abs_div, abs_mul, abs_sub_comm T y]

abbrev ExactReciprocalError := p079_l45

theorem p080_l04 (t : ℕ → ℝ) (T : ℝ) (ht : Tendsto t atTop (𝓝 T)) (hT : T ≠ 0) :
    ∀ᶠ n in atTop, |T| / 2 ≤ |t n| := by
  exact (ht.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hT)))).mono
    fun _ h => le_of_lt h

abbrev EventualHalfMagnitudeBound := p080_l04

theorem p079_l64 (y T ε : ℝ) (hT : T ≠ 0) (hε : 0 < ε)
    (h₁ : |y - T| < |T| / 2) (h₂ : |y - T| < ε * |T| ^ 2 / 2) :
    |1 / y - 1 / T| < ε := by
  have hT' := abs_pos.mpr hT
  have hy : |T| / 2 < |y| := by
    linarith [(abs_le.mp (abs_abs_sub_abs_le_abs_sub y T)).1]
  have hy' : 0 < |y| := (half_pos hT').trans hy
  rw [p079_l45 y T (abs_pos.mp hy') hT, div_lt_iff₀ (mul_pos hy' hT')]
  linarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hy hT') hε]

abbrev ReciprocalToleranceAwayFromZero := p079_l64

theorem theorem_2_17 (s t : ℕ → ℝ) (S T : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T))
    (hevery : ∀ n, t n ≠ 0) (hT : T ≠ 0) :
    Tendsto (fun n => s n / t n) atTop (𝓝 (S / T)) := by
  simpa only [div_eq_mul_inv, one_mul] using
    theorem_2_16 s (fun n => 1 / t n) S (1 / T) hs (p079_l18 t T ht hevery hT)

abbrev LimitOfQuotient := theorem_2_17

theorem exercise_2_7_1 (s t : ℕ → ℝ) (S T : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n => s n - t n) atTop (𝓝 (S - T)) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq] at hs ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨max N M, fun n hn => ?_⟩
  have h₁ := hN n ((le_max_left N M).trans hn)
  have h₂ := hM n ((le_max_right N M).trans hn)
  calc
    |s n - t n - (S - T)| = |(s n - S) + -(t n - T)| := by congr 1; ring
    _ ≤ |s n - S| + |-(t n - T)| := abs_add_le _ _
    _ < ε := by rw [abs_neg]; linarith

abbrev DifferenceLimitByHalvingTolerance := exercise_2_7_1

theorem exercise_2_7_2 (s : ℕ → ℝ) (S : ℝ) (hs : Tendsto s atTop (𝓝 S)) :
    Tendsto (fun n => s n ^ 2) atTop (𝓝 (S ^ 2)) := by
  simpa only [pow_two] using theorem_2_16 s s S S hs hs

abbrev SquareLimitByMultiplication := exercise_2_7_2

theorem exercise_2_7_2_direct (s : ℕ → ℝ) (S : ℝ) (hs : Tendsto s atTop (𝓝 S)) :
    Tendsto (fun n => s n ^ 2) atTop (𝓝 (S ^ 2)) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq] at hs ⊢
  intro ε hε
  have hC : 0 < 1 + 2 * |S| := by positivity
  obtain ⟨N, hN⟩ := hs _ (lt_min zero_lt_one (div_pos hε hC))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hN n hn)
  have bound : |s n + S| ≤ 1 + 2 * |S| := by
    calc
      |s n + S| = |s n - S + S + S| := by rw [sub_add_cancel]
      _ ≤ |s n - S + S| + |S| := abs_add_le _ _
      _ ≤ 1 + 2 * |S| := by linarith [abs_add_le (s n - S) S]
  rw [sq_sub_sq, abs_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_lt ((lt_div_iff₀ hC).mp h₂)

abbrev SquareLimitByEpsilon := exercise_2_7_2_direct

theorem p074_l28 :
    (∀ n : ℕ, ((n : ℝ) + 1) ^ 2 / (2 * ((n : ℝ) + 1) ^ 2 + 1) =
      1 / (2 + 1 / ((n : ℝ) + 1) ^ 2)) ∧
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 2 + 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => 1 / (2 + 1 / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 (1 / 2)) := by
  have h₁ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using
      exercise_2_7_2 (fun n => 1 / ((n : ℝ) + 1)) 0 tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂ : Tendsto (fun n : ℕ => 2 + 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 2) := by
    simpa only [add_zero] using (theorem_2_15 (fun _ => 2) _ 2 0 tendsto_const_nhds h₁).1
  refine ⟨?_, h₁, h₂, theorem_2_17 (fun _ => 1) _ 1 2 tendsto_const_nhds h₂
    (fun n => by positivity) (by norm_num)⟩
  intro n
  have hx : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity), mul_add, mul_div_cancel₀ _ hx]
  ring

abbrev QuadraticQuotientLimitSteps := p074_l28

theorem exercise_2_7_3 :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (2 * ((n : ℝ) + 1) ^ 2 + 1))
      atTop (𝓝 (1 / 2)) := by
  exact p074_l28.2.2.2.congr fun n => (p074_l28.1 n).symm

abbrev QuadraticQuotientByLimitLaws := exercise_2_7_3

theorem exercise_2_7_4_bound (x y S T : ℝ) :
    |x * y - S * T| ≤ |(x - S) * (y - T)| + |S * (y - T)| + |T * (x - S)| := by
  rw [show x * y - S * T = (x - S) * (y - T) + S * (y - T) + T * (x - S) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

abbrev ThreeTermProductError := exercise_2_7_4_bound

theorem exercise_2_7_4 (s t : ℕ → ℝ) (S T : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n => s n * t n) atTop (𝓝 (S * T)) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq] at hs ht ⊢
  intro ε hε
  have hC : 0 < 1 + |S| + |T| := by positivity
  let δ := ε / (1 + |S| + |T|)
  have hδ : 0 < δ := div_pos hε hC
  obtain ⟨N, hN⟩ := hs _ (lt_min zero_lt_one hδ)
  obtain ⟨M, hM⟩ := ht δ hδ
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hN n ((le_max_left N M).trans hn))
  have h₃ := hM n ((le_max_right N M).trans hn)
  apply lt_of_le_of_lt (exercise_2_7_4_bound (s n) (t n) S T)
  simp only [abs_mul]
  calc
    _ < 1 * δ + |S| * δ + |T| * δ :=
      add_lt_add_of_lt_of_le
        (add_lt_add_of_lt_of_le
          ((mul_le_mul_of_nonneg_right h₁.le (abs_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left h₃ zero_lt_one))
          (mul_le_mul_of_nonneg_left h₃.le (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left h₂.le (abs_nonneg _))
    _ = ε := by rw [← add_mul, ← add_mul]; exact mul_div_cancel₀ _ hC.ne'

abbrev ProductLimitByThreeTermBound := exercise_2_7_4

private theorem alternating_signs :
    ∃ s : ℕ → ℝ, (¬ ∃ S, Tendsto s atTop (𝓝 S)) ∧ ∀ n, s n * s n = 1 := by
  let s (n : ℕ) := (-1 : ℝ) ^ n
  have hp (n : ℕ) : s n * s n = 1 := by
    unfold s
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  refine ⟨s, ?_, hp⟩
  rintro ⟨S, hS⟩
  have hshift : Tendsto (fun n => s (n + 1)) atTop (𝓝 S) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS
  have hneg : Tendsto (fun n => s (n + 1)) atTop (𝓝 (-S)) := by
    apply hS.neg.congr
    intro n
    simp [s, pow_succ]
  have hzero : S = 0 := by linarith [tendsto_nhds_unique hshift hneg]
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (S * S)) :=
    (hS.mul hS).congr hp
  have h : S * S = 1 := tendsto_nhds_unique hone tendsto_const_nhds
  norm_num [hzero] at h

theorem exercise_2_7_5_a :
    ∃ s t : ℕ → ℝ, (¬ ∃ S, Tendsto s atTop (𝓝 S)) ∧
      (¬ ∃ T, Tendsto t atTop (𝓝 T)) ∧
      Tendsto (fun n => s n + t n) atTop (𝓝 0) := by
  obtain ⟨s, hs, _⟩ := alternating_signs
  refine ⟨s, fun n => -s n, hs, ?_, by simp only [add_neg_cancel]; exact tendsto_const_nhds⟩
  rintro ⟨T, ht⟩
  exact hs ⟨-T, by simpa using ht.neg⟩

abbrev DivergentSummandsCanCancel := exercise_2_7_5_a

theorem exercise_2_7_5_b :
    ∃ s t : ℕ → ℝ, (¬ ∃ S, Tendsto s atTop (𝓝 S)) ∧
      (¬ ∃ T, Tendsto t atTop (𝓝 T)) ∧
      Tendsto (fun n => s n * t n) atTop (𝓝 1) := by
  obtain ⟨s, hs, hp⟩ := alternating_signs
  exact ⟨s, s, hs, hs, by simp only [hp]; exact tendsto_const_nhds⟩

abbrev DivergentFactorsWithConstantProduct := exercise_2_7_5_b

theorem exercise_2_7_5_c (s t : ℕ → ℝ) (S U : ℝ) (hs : Tendsto s atTop (𝓝 S))
    (hu : Tendsto (fun n => s n + t n) atTop (𝓝 U)) :
    Tendsto t atTop (𝓝 (U - S)) := by
  exact (hu.sub hs).congr fun n => add_sub_cancel_left (s n) (t n)

abbrev RecoverLimitOfOtherSummand := exercise_2_7_5_c

theorem exercise_2_7_5_d :
    ∃ s t : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun n => s n * t n) atTop (𝓝 0) ∧
      ¬ ∃ T, Tendsto t atTop (𝓝 T) := by
  obtain ⟨t, ht, _⟩ := alternating_signs
  exact ⟨fun _ => 0, t, tendsto_const_nhds, by simp only [zero_mul]; exact tendsto_const_nhds, ht⟩

abbrev ZeroFactorHidesDivergence := exercise_2_7_5_d

private theorem shifted_positions_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  simpa [Function.comp_def] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

theorem exercise_2_7_5_e :
    ∃ s : ℕ → ℝ, (∀ n, s n ≠ 0) ∧ Tendsto s atTop (𝓝 0) ∧
      ¬ ∃ L, Tendsto (fun n => 1 / s n) atTop (𝓝 L) := by
  refine ⟨fun n => 1 / ((n : ℝ) + 1), fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  rintro ⟨L, hL⟩
  apply not_tendsto_nhds_of_tendsto_atTop shifted_positions_atTop L
  simpa only [one_div_div, div_one] using hL

abbrev ReciprocalOfNullSequenceMayDiverge := exercise_2_7_5_e

theorem exercise_2_7_5_f (s : ℕ → ℝ) (hs : ∃ S, Tendsto s atTop (𝓝 S)) :
    ∃ L, Tendsto (fun n => s n ^ 2) atTop (𝓝 L) := by
  obtain ⟨S, hS⟩ := hs
  exact ⟨S ^ 2, exercise_2_7_2 s S hS⟩

abbrev SquaringPreservesConvergence := exercise_2_7_5_f

theorem exercise_2_7_5_g :
    ∃ s : ℕ → ℝ, Tendsto (fun n => s n ^ 2) atTop (𝓝 1) ∧
      ¬ ∃ S, Tendsto s atTop (𝓝 S) := by
  obtain ⟨s, hs, hp⟩ := alternating_signs
  exact ⟨s, by simp only [pow_two, hp]; exact tendsto_const_nhds, hs⟩

abbrev SquaredConvergenceDoesNotRecoverSigns := exercise_2_7_5_g

theorem exercise_2_7_6 :
    (∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 1) ∧ ¬ ∃ q : ℕ → ℝ, ∀ n, q n * t n = 1) ∧
    (∃ t : ℕ → ℝ, (∀ n, t n ≠ 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ¬ ∃ L, Tendsto (fun n => 1 / t n) atTop (𝓝 L)) := by
  refine ⟨⟨fun n => if n = 0 then 0 else 1, ?_, ?_⟩, exercise_2_7_5_e⟩
  · apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    exact (eventually_ne_atTop 0).mono fun n hn => (if_neg hn).symm
  · rintro ⟨q, hq⟩
    simpa using hq 0

abbrev DenominatorDomainAndLimitObstructions := exercise_2_7_6

theorem p081_l15 (s t : ℕ → ℝ) (S T : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T)) (hT : T ≠ 0) :
    (∀ᶠ n in atTop, t n ≠ 0) ∧
    ∀ q : ℕ → ℝ, (∀ n, t n ≠ 0 → q n = s n / t n) → Tendsto q atTop (𝓝 (S / T)) := by
  refine ⟨ht.eventually_ne hT, fun q hq => ?_⟩
  exact (hs.div ht hT).congr' ((ht.eventually_ne hT).mono fun n hn => (hq n hn).symm)

abbrev FillingUndefinedQuotientsDoesNotChangeLimit := p081_l15

/- A cutoff for a fixed tolerance does not by itself control a tolerance varying with n.
   The missing uniformity follows here from the convergence of the other factor. -/
theorem exercise_2_7_7 :
    ∃ s t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ n, ¬ |t n - 0| < 1 / (2 * |s n| + 1) := by
  refine ⟨fun n => (n : ℝ) + 1, fun n => 1 / ((n : ℝ) + 1),
    tendsto_one_div_add_atTop_nhds_zero_nat, fun n => ?_⟩
  rw [sub_zero, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact not_lt.mpr (one_div_le_one_div_of_le (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))

abbrev MovingToleranceNeedsUniformControl := exercise_2_7_7

theorem exercise_2_7_7_repair (s t : ℕ → ℝ) (S T ε : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |t n - T| < ε / (2 * |s n| + 1) := by
  have hpos : 0 < 2 * (|S| + 1) + 1 := by positivity
  have hb : ∀ᶠ n in atTop, |s n| < |S| + 1 :=
    hs.abs.eventually (gt_mem_nhds (lt_add_one _))
  have he := Metric.tendsto_nhds.mp ht _ (div_pos hε hpos)
  filter_upwards [hb, he] with n hn he'
  rw [Real.dist_eq] at he'
  exact he'.trans_le (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith))

abbrev UniformToleranceFromConvergentFactor := exercise_2_7_7_repair

theorem exercise_2_7_8_obstruction :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1)) atTop atTop ∧
    Tendsto (fun n : ℕ => √((n : ℝ) + 1 + 1)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1 + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) shifted_positions_atTop
  exact ⟨Real.tendsto_sqrt_atTop.comp shifted_positions_atTop, Real.tendsto_sqrt_atTop.comp h⟩

abbrev BothRadicalsGrowWithoutBound := exercise_2_7_8_obstruction

theorem exercise_2_7_8 :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1 + 1) - √((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ => √((n : ℝ) + 1 + 1) + √((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (Real.sqrt_nonneg _))
      exercise_2_7_8_obstruction.2
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsum).congr
  intro n
  have hd : √((n : ℝ) + 1 + 1) + √((n : ℝ) + 1) ≠ 0 := by positivity
  apply (div_eq_iff hd).mpr
  rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

abbrev ConsecutiveRootDifferenceLimit := exercise_2_7_8

theorem exercise_2_7_8_scaled :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1) * (√((n : ℝ) + 1 + 1) - √((n : ℝ) + 1)))
      atTop (𝓝 (1 / 2)) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (exercise_2_7_8.pow 2)).div_const 2
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero] at h
  apply h.congr
  intro n
  change (1 - (√((n : ℝ) + 1 + 1) - √((n : ℝ) + 1)) ^ 2) / 2 = _
  have h₁ := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 + 1 by positivity)
  linarith

abbrev ScaledConsecutiveRootDifferenceLimit := exercise_2_7_8_scaled

theorem p082_l19 (f : ℝ → ℝ) (y : ℝ) :
    ContinuousAt f y ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x : ℝ⦄, |x - y| < δ → |f x - f y| < ε := by
  rw [Metric.continuousAt_iff]
  simp only [Real.dist_eq]

abbrev RealContinuityByEpsilonDelta := p082_l19

theorem exercise_2_7_9 (f : ℝ → ℝ) (s : ℕ → ℝ) (y : ℝ)
    (hf : ContinuousAt f y) (hs : Tendsto s atTop (𝓝 y)) :
    Tendsto (fun n => f (s n)) atTop (𝓝 (f y)) := by
  exact hf.tendsto.comp hs

abbrev ContinuousMapPreservesSequenceLimit := exercise_2_7_9

theorem exercise_2_7_9_square (s : ℕ → ℝ) (S : ℝ) (hs : Tendsto s atTop (𝓝 S)) :
    Tendsto (fun n => s n ^ 2) atTop (𝓝 (S ^ 2)) := by
  exact exercise_2_7_9 (fun x => x ^ 2) s S (continuousAt_pow S 2) hs

abbrev SquareLimitByContinuity := exercise_2_7_9_square

end Bruckner.ElementaryRealAnalysis.Chapter02
