import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.GCongr

/-! Exercises 3.5.13–16. Counts in the denominators are positive; in particular
the weighted series in 3.5.14 starts at the first positive integer. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Finset Filter
open scoped Topology

theorem exercise_3_5_13 (a b : ℕ → ℝ) (n : ℕ) :
    |∑ k ∈ range n, a k * b k| ≤
      √(∑ k ∈ range n, a k ^ 2) * √(∑ k ∈ range n, b k ^ 2) := by
  calc
    _ ≤ ∑ k ∈ range n, |a k * b k| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simpa only [abs_mul, sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt (range n) (fun k => |a k|) (fun k => |b k|)

abbrev CauchySchwarzForFinitePrefixes := exercise_3_5_13

theorem exercise_3_5_14_obstruction {p : ℝ} (hp : 1 / 2 < p) :
    ¬ ∃ y : ℝ, (0 : ℝ) ^ p * y = √(1 : ℝ) := by
  simp [Real.zero_rpow (show p ≠ 0 by linarith)]

abbrev ZerothWeightHasNoQuotientForUnitNumerator := @exercise_3_5_14_obstruction

private theorem inversePowerSquares {p : ℝ} (hp : 1 / 2 < p) :
    Summable (fun k : ℕ => (1 / (((k : ℝ) + 1) ^ p)) ^ 2) := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr
    (show (1 : ℝ) < p * 2 by linarith))
  refine hs.congr (fun k => ?_)
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_mul (show 0 ≤ (k : ℝ) + 1 by positivity), Real.rpow_two,
    div_pow, one_pow]

theorem exercise_3_5_14_corrected {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h : ∃ x, OrderedSum a x) {p : ℝ} (hp : 1 / 2 < p) :
    ∃ y, OrderedSum (fun k => √(a k) / (((k : ℝ) + 1) ^ p)) y := by
  let b := fun k : ℕ => 1 / (((k : ℝ) + 1) ^ p)
  obtain ⟨M, hM⟩ := (p154_l31 ha).mp h
  obtain ⟨N, hN⟩ := (p154_l31 (fun k => sq_nonneg (b k))).mp
    ⟨_, (inversePowerSquares hp).hasSum.tendsto_sum_nat⟩
  apply (p154_l31 (fun k => show 0 ≤ √(a k) / (((k : ℝ) + 1) ^ p) by positivity)).mpr
  refine ⟨√M * √N, fun n => ?_⟩
  calc
    _ = ∑ k ∈ range n, √(a k) * b k := by simp only [b, mul_one_div]
    _ ≤ √(∑ k ∈ range n, √(a k) ^ 2) * √(∑ k ∈ range n, b k ^ 2) :=
      (le_abs_self _).trans (exercise_3_5_13 (fun k => √(a k)) b n)
    _ ≤ √M * √N := by
      simp only [fun k => Real.sq_sqrt (ha k)]
      exact mul_le_mul (Real.sqrt_le_sqrt (hM n)) (Real.sqrt_le_sqrt (hN n))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

abbrev WeightedSquareRootsByCauchySchwarz := @exercise_3_5_14_corrected

theorem exercise_3_5_14_without_schwarz {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h : ∃ x, OrderedSum a x) {p : ℝ} (hp : 1 / 2 < p) :
    ∃ y, OrderedSum (fun k => √(a k) / (((k : ℝ) + 1) ^ p)) y := by
  have hs := ((Criteria.nonneg ha).mp h).add (inversePowerSquares hp)
  apply (Criteria.nonneg (fun k => show 0 ≤ √(a k) / (((k : ℝ) + 1) ^ p) by positivity)).mpr
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  rw [← mul_one_div]
  nlinarith [sq_nonneg (√(a k) - 1 / (((k : ℝ) + 1) ^ p)), Real.sq_sqrt (ha k),
    ha k, sq_nonneg (1 / (((k : ℝ) + 1) ^ p))]

abbrev WeightedSquareRootsByElementaryComparison := @exercise_3_5_14_without_schwarz

namespace Criteria

private noncomputable def logTerm (q n : ℕ) : ℝ :=
  1 / ((n : ℝ) * (((Nat.log 2 n : ℝ) + 1) ^ q))

private theorem logTermTest (q : ℕ) : Summable (logTerm q) ↔ 1 < q := by
  have h0 : ∀ n, 0 ≤ logTerm q n := by intro n; unfold logTerm; positivity
  have hm : ∀ ⦃m n⦄, 0 < m → m ≤ n → logTerm q n ≤ logTerm q m := by
    intro m n hm hmn
    unfold logTerm
    apply one_div_le_one_div_of_le (by positivity)
    have hl : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hmn
    gcongr
  rw [← summable_condensed_iff_of_nonneg h0 hm]
  have heq (k : ℕ) : (2 : ℝ) ^ k * logTerm q (2 ^ k) = 1 / (((k + 1 : ℕ) : ℝ) ^ q) := by
    unfold logTerm
    rw [Nat.log_pow (by decide : 1 < 2), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp
  simp only [heq]
  exact (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ q) 1).trans
    Real.summable_one_div_nat_pow

end Criteria

/-- At the endpoint use a squared logarithmic correction. Taking the square
root and weighting removes exactly one logarithmic factor. -/
theorem exercise_3_5_14_sharp {p : ℝ} (hp : p ≤ 1 / 2) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ (∃ x, OrderedSum a x) ∧
      ¬ ∃ y, OrderedSum (fun k => √(a k) / (((k : ℝ) + 1) ^ p)) y := by
  let a := fun k => Criteria.logTerm 2 (k + 1)
  have ha : Summable a := (summable_nat_add_iff 1).mpr ((Criteria.logTermTest 2).mpr (by decide))
  refine ⟨a, fun k => by unfold a Criteria.logTerm; positivity, ⟨_, ha.hasSum.tendsto_sum_nat⟩, ?_⟩
  intro h
  have hs := (Criteria.nonneg (fun k => show 0 ≤ √(a k) / (((k : ℝ) + 1) ^ p)
    by positivity)).mp h
  apply (lt_irrefl (1 : ℕ))
  apply (Criteria.logTermTest 1).mp
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun k => by unfold Criteria.logTerm; positivity)
    (fun k => ?_) hs
  calc
    Criteria.logTerm 1 (k + 1) = √(a k) / √((k : ℝ) + 1) := by
      unfold a Criteria.logTerm
      rw [Nat.cast_add, Nat.cast_one, pow_one, Real.sqrt_div (by norm_num), Real.sqrt_one,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), div_div,
        mul_right_comm, Real.mul_self_sqrt (by positivity)]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) hp

abbrev WeightedSquareRootsSharpExponent := @exercise_3_5_14_sharp

theorem note_3_5_15 (a : ℕ → ℝ) (n : ℕ) :
    |∑ k ∈ range n, √((k : ℝ) + 1) * a k| ≤
      (n : ℝ) * √(∑ k ∈ range n, a k ^ 2) := by
  refine (exercise_3_5_13 (fun k => √((k : ℝ) + 1)) a n).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_left (Nat.cast_nonneg n)).mpr
  calc
    _ ≤ ∑ _k ∈ range n, (n : ℝ) := by
      refine sum_le_sum (fun k hk => ?_)
      rw [Real.sq_sqrt (by positivity)]
      exact_mod_cast (show k + 1 ≤ n from mem_range.mp hk)
    _ = (n : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul, sq]

abbrev RootWeightedPrefixBound := note_3_5_15

theorem exercise_3_5_15 {a : ℕ → ℝ} (h : ∃ x, OrderedSum (fun k => a k ^ 2) x) :
    limsup (fun n : ℕ =>
      (((∑ k ∈ range (n + 1), √((k : ℝ) + 1) * a k) / ((n : ℝ) + 1) : ℝ) : EReal))
      atTop < ⊤ := by
  obtain ⟨M, hM⟩ := (p154_l31 (fun k => sq_nonneg (a k))).mp h
  refine lt_of_le_of_lt (limsup_le_of_le isCobounded_le_of_bot ?_) (EReal.coe_lt_top (√M))
  refine Eventually.of_forall (fun n => EReal.coe_le_coe_iff.mpr ?_)
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  have hn := note_3_5_15 a (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at hn
  rw [mul_comm (√M)]
  exact (le_abs_self _).trans (hn.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM _)) (by positivity)))

abbrev SquareSummabilityBoundsWeightedLimsup := @exercise_3_5_15

theorem note_3_5_16 {u : ℕ → ℝ} (hu : ∀ k, 0 < u k) (n : ℕ) :
    (n : ℝ) ^ 2 ≤ (∑ k ∈ range n, u k) * ∑ k ∈ range n, 1 / u k := by
  have he (k : ℕ) : √(u k) * √(1 / u k) = 1 := by
    rw [← Real.sqrt_mul (hu k).le, mul_one_div, div_self (hu k).ne', Real.sqrt_one]
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun k => √(u k)) (fun k => √(1 / u k))
  simpa only [he, sum_const, card_range, nsmul_eq_mul, mul_one,
    fun k => Real.sq_sqrt (hu k).le, fun k => Real.sq_sqrt (one_div_nonneg.mpr (hu k).le)]
    using h

abbrev ReciprocalSumsProductBound := @note_3_5_16

theorem exercise_3_5_16 {u : ℕ → ℝ} (hu : ∀ k, 0 < u k) {s t : ℝ}
    (hs : Tendsto (fun n => (∑ k ∈ range (n + 1), u k) / ((n : ℝ) + 1)) atTop (𝓝 s))
    (ht : Tendsto (fun n => (∑ k ∈ range (n + 1), 1 / u k) / ((n : ℝ) + 1)) atTop (𝓝 t)) :
    1 ≤ s * t := by
  apply ge_of_tendsto' (hs.mul ht)
  intro n
  rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul, ← sq]
  simpa only [Nat.cast_add, Nat.cast_one] using note_3_5_16 hu (n + 1)

abbrev ProductOfReciprocalMeanLimits := @exercise_3_5_16

end Bruckner.ElementaryRealAnalysis.Chapter03
