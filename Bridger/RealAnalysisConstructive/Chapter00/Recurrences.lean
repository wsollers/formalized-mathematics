import Bridger.RealAnalysisConstructive.Chapter00.Naturals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exercises 7–9. Polynomial witnesses, the two characteristic roots and escape estimates. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

def powerQuotient {R : Type} [CommRing R] (x y : R) : ℕ → R
  | 0 => 0
  | k + 1 => x ^ k + y * powerQuotient x y k

theorem exercise_0_2_7_hint (R : Type) [CommRing R] (x y : R) (n : ℕ) :
    x ^ n - y ^ n = (x - y) * powerQuotient x y n := by
  induction n with
  | zero => simp [powerQuotient]
  | succ k ih =>
    calc
      _ = (x ^ (k + 1) - y * x ^ k) + y * (x ^ k - y ^ k) := by rw [pow_succ y]; ring
      _ = _ := by rw [ih, powerQuotient, pow_succ]; ring

abbrev RecursivePolynomialQuotient := exercise_0_2_7_hint

open MvPolynomial in
theorem exercise_0_2_7_difference (n : ℕ) :
    let x : MvPolynomial (Fin 2) ℤ := X 0
    let y : MvPolynomial (Fin 2) ℤ := X 1
    x - y ∣ x ^ n - y ^ n := by
  intro x y
  exact ⟨powerQuotient x y n, exercise_0_2_7_hint _ x y n⟩

abbrev PolynomialDifferenceDivisibility := exercise_0_2_7_difference

open MvPolynomial in
theorem exercise_0_2_7_sum (n : ℕ) (hn : Odd n) :
    let x : MvPolynomial (Fin 2) ℤ := X 0
    let y : MvPolynomial (Fin 2) ℤ := X 1
    x + y ∣ x ^ n + y ^ n := by
  intro x y
  refine ⟨powerQuotient x (-y) n, ?_⟩
  simpa only [hn.neg_pow, sub_neg_eq_add] using exercise_0_2_7_hint _ x (-y) n

abbrev OddPolynomialSumDivisibility := exercise_0_2_7_sum

abbrev exercise_0_2_8_sequence := Nat.fib

abbrev FibonacciSequence := exercise_0_2_8_sequence

theorem exercise_0_2_8_recurrence :
    Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧
    ∀ n : ℕ, 3 ≤ n → Nat.fib n = Nat.fib (n - 1) + Nat.fib (n - 2) := by
  refine ⟨Nat.fib_one, Nat.fib_two, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [add_comm 2 k, Nat.fib_add_two, show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega, add_comm (Nat.fib k)]

abbrev FibonacciOneBasedRecurrence := exercise_0_2_8_recurrence

noncomputable def alpha : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def beta : ℝ := (1 - Real.sqrt 5) / 2

theorem exercise_0_2_8_hint : alpha + 1 = alpha ^ 2 ∧ beta + 1 = beta ^ 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold alpha beta
  constructor <;> nlinarith

abbrev FibonacciRootEquations := exercise_0_2_8_hint

theorem exercise_0_2_8 (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) = (alpha ^ n - beta ^ n) / Real.sqrt 5 := by
  let good : Set ℕ := {k | (Nat.fib k : ℝ) * Real.sqrt 5 = alpha ^ k - beta ^ k}
  have goodAll : good = Set.univ := by
    apply p019_l14
    · simp [good]
    · intro k prev
      cases k with
      | zero =>
        simp [good, alpha, beta]
        <;> ring
      | succ j =>
        have h₀ := prev j (Nat.le_succ j)
        have h₁ := prev (j + 1) le_rfl
        simp only [good, Set.mem_setOf_eq] at h₀ h₁ ⊢
        change (Nat.fib (j + 2) : ℝ) * Real.sqrt 5 = alpha ^ (j + 2) - beta ^ (j + 2)
        rw [Nat.fib_add_two, Nat.cast_add, add_mul, h₀, h₁, pow_add alpha j 2, pow_add beta j 2,
          ← exercise_0_2_8_hint.1, ← exercise_0_2_8_hint.2, pow_succ alpha, pow_succ beta]
        ring
  apply (eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5))).mpr
  show n ∈ good
  rw [goodAll]
  exact Set.mem_univ n

abbrev FibonacciClosedForm := exercise_0_2_8

-- Keep the initial excess in the invariant; losing it at N = 0 spoils the next step.
theorem exercise_0_2_9_corrected (E : Type) [NormedAddCommGroup E] (Z : ℕ → E)
    (ε : ℝ) (hε : 0 < ε) (h₀ : Z 0 = 0) (h₁ : ‖Z 1‖ = 2 + ε)
    (step : ∀ k : ℕ, ‖Z k‖ ^ 2 - ‖Z 1‖ ≤ ‖Z (k + 1)‖) (N : ℕ) :
    2 + N * ε ≤ ‖Z (N + 1)‖ := by
  have invariantBound : 2 + ε + N * ε ≤ ‖Z (N + 1)‖ := by
    induction N with
    | zero => simp [h₁]
    | succ n ih =>
      have h := step (n + 1)
      rw [h₁] at h
      rw [Nat.cast_succ]
      nlinarith [sq_nonneg (‖Z (n + 1)‖ - 2),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le]
  linarith

abbrev MandelbrotEscapeBound := exercise_0_2_9_corrected

noncomputable def escapeExample : ℕ → ℝ
  | 0 => 0
  | k + 1 => 3 ^ (2 ^ k : ℕ)

theorem exercise_0_2_9_counterexample :
    escapeExample 0 = 0 ∧ ‖escapeExample 1‖ = 2 + 1 ∧
    (∀ k, ‖escapeExample k‖ ^ 2 - ‖escapeExample 1‖ ≤ ‖escapeExample (k + 1)‖) ∧
    ¬ 2 + (1 : ℝ) * 8 ≤ ‖escapeExample (1 + 1)‖ := by
  refine ⟨rfl, by norm_num [escapeExample, Real.norm_eq_abs], ?_,
    by norm_num [escapeExample, Real.norm_eq_abs]⟩
  intro k
  cases k with
  | zero => norm_num [escapeExample, Real.norm_eq_abs]
  | succ k =>
    have e : escapeExample (k + 1 + 1) = escapeExample (k + 1) ^ 2 := by
      rw [escapeExample, escapeExample, pow_succ (2 : ℕ), pow_mul]
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, sq_abs]
    exact sub_le_self _ (abs_nonneg _)

abbrev IndependentEscapeRateFails := exercise_0_2_9_counterexample

end Bridger.RealAnalysisConstructive.Chapter00
