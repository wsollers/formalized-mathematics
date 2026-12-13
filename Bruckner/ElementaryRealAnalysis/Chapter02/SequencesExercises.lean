import Bruckner.ElementaryRealAnalysis.Chapter02.Sequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith

/-! # §2.2 · Exercises and Notes 9–11 (PDF 58–59, 120–121) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

noncomputable section

theorem exercise_2_2_1 :
    ∃! x : ℕ → ℕ, StrictMono x ∧ Set.range x = {p | Nat.Prime p} ∧
      [x 0, x 1, x 2, x 3, x 4, x 5] = [2, 3, 5, 7, 11, 13] := by
  refine ⟨Nat.nth Nat.Prime, ⟨Nat.nth_strictMono Nat.infinite_setOf_prime,
    Nat.range_nth_of_infinite Nat.infinite_setOf_prime, ?_⟩, ?_⟩
  · have h := Nat.nth_count (by decide : Nat.Prime 13)
    rw [show Nat.count Nat.Prime 13 = 5 by decide] at h
    simp [h]
  · rintro x ⟨hx, hr, _⟩
    have hmem (n : ℕ) : ∀ hf : (setOf Nat.Prime).Finite, n < hf.toFinset.card :=
      fun hf => (Nat.infinite_setOf_prime hf).elim
    apply funext
    intro n
    refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := Nat.Prime) x ?_ ?_
      (hx.strictMonoOn _) (hmem n)
    · intro p hp
      obtain ⟨k, hk⟩ := (show p ∈ Set.range x by rw [hr]; exact hp)
      exact ⟨k, hmem k, hk⟩
    · intro k _
      rw [← show Set.range x = setOf Nat.Prime from hr]
      exact Set.mem_range_self k

abbrev PrimesInNaturalOrder := exercise_2_2_1

theorem exercise_2_2_2 :
    ∃ x y : RealSequence, [x 0, x 1, x 2, x 3, x 4] = [3, 1, 4, 1, 5] ∧
      [y 0, y 1, y 2, y 3, y 4] = [3, 1, 4, 1, 5] ∧ x 5 = 1 ∧ y 5 = 9 ∧ x ≠ y := by
  let f (a : ℝ) : ℕ → ℝ
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 1
    | 4 => 5
    | _ => a
  refine ⟨f 1, f 9, rfl, rfl, rfl, rfl, fun he => ?_⟩
  have h : (1 : ℝ) = 9 := congrFun he 5
  norm_num at h

abbrev AmbiguousFifthPlacePrefix := exercise_2_2_2

private def fifthCorrection (c : ℝ) (n : ℕ) : ℝ :=
  c * n * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ) / 24

theorem note_2_2_3 (c : ℝ) :
    let f := fifthCorrection c
    [f 0, f 1, f 2, f 3, f 4] = [0, 0, 0, 0, c] := by
  norm_num [fifthCorrection]
  <;> ring

abbrev FifthPlaceCorrection := note_2_2_3

private def adjustedEvens (c : ℝ) (n : ℕ) : ℝ :=
  2 * (n + 1 : ℝ) + fifthCorrection (c - 10) n

theorem exercise_2_2_3 :
    ∃ x y : RealSequence, [x 0, x 1, x 2, x 3] = [2, 4, 6, 8] ∧
      [y 0, y 1, y 2, y 3] = [2, 4, 6, 8] ∧ x ≠ y := by
  refine ⟨fun n => 2 * (n + 1 : ℝ), adjustedEvens 11, by norm_num, ?_, fun he => ?_⟩
  · norm_num [adjustedEvens, fifthCorrection]
  · have h := congrFun he 4
    norm_num [adjustedEvens, fifthCorrection] at h

abbrev TwoExtensionsOfEvenPrefix := exercise_2_2_3

theorem exercise_2_2_4 :
    let x := adjustedEvens Real.pi
    [x 0, x 1, x 2, x 3, x 4] = [2, 4, 6, 8, Real.pi] := by
  norm_num [adjustedEvens, fifthCorrection] <;> ring

abbrev EvenPrefixThenPi := exercise_2_2_4

private def progression (x : RealSequence) : Prop :=
  (∃ d, ArithmeticProgression x d) ∨ ∃ r, GeometricProgression x r

theorem exercise_2_2_5_a (x : RealSequence) :
    (x 0 = 7 ∧ x 1 = 4 ∧ x 2 = 1 ∧ progression x) ↔
      (x 3 = -2 ∧ ∀ n : ℕ, x n = 7 + n * (-3 : ℝ)) := by
  constructor
  · rintro ⟨h₀, h₁, h₂, ⟨d, hd⟩ | ⟨r, hr⟩⟩
    · have h := hd 0
      rw [h₀, h₁] at h
      have e : d = -3 := by linarith
      subst d
      have f := (p055_l44 x 7 (-3)).mp ⟨h₀, hd⟩
      exact ⟨by rw [f]; norm_num, f⟩
    · have a := hr 0
      have b := hr 1
      rw [h₀, h₁] at a
      rw [h₁, h₂] at b
      linarith
  · rintro ⟨_, f⟩
    exact ⟨by rw [f]; norm_num, by rw [f]; norm_num, by rw [f]; norm_num,
      Or.inl ⟨-3, ((p055_l44 x 7 (-3)).mpr f).2⟩⟩

abbrev DescendingByThree := exercise_2_2_5_a

theorem exercise_2_2_5_b (x : RealSequence) :
    (x 0 = 1 / 10 ∧ x 1 = 1 / 100 ∧ x 2 = 1 / 1000 ∧ progression x) ↔
      (x 3 = 1 / 10000 ∧ ∀ n : ℕ, x n = (1 / 10) * (1 / 10) ^ n) := by
  constructor
  · rintro ⟨h₀, h₁, h₂, ⟨d, hd⟩ | ⟨r, hr⟩⟩
    · have a := hd 0
      have b := hd 1
      rw [h₀, h₁] at a
      rw [h₁, h₂] at b
      linarith
    · have h := hr 0
      rw [h₀, h₁] at h
      have e : r = 1 / 10 := by linarith
      subst r
      have f := (p056_l16 x (1 / 10) (1 / 10)).mp ⟨h₀, hr⟩
      exact ⟨by rw [f]; norm_num, f⟩
  · rintro ⟨_, f⟩
    exact ⟨by rw [f]; norm_num, by rw [f]; norm_num, by rw [f]; norm_num,
      Or.inr ⟨1 / 10, ((p056_l16 x (1 / 10) (1 / 10)).mpr f).2⟩⟩

abbrev SuccessiveTenths := exercise_2_2_5_b

theorem exercise_2_2_5_c (x : RealSequence) :
    (x 0 = 2 ∧ x 1 = Real.sqrt 2 ∧ x 2 = 1 ∧ progression x) ↔
      (x 3 = Real.sqrt 2 / 2 ∧ ∀ n : ℕ, x n = 2 * (Real.sqrt 2 / 2) ^ n) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · rintro ⟨h₀, h₁, h₂, ⟨d, hd⟩ | ⟨r, hr⟩⟩
    · have a := hd 0
      have b := hd 1
      rw [h₀, h₁] at a
      rw [h₁, h₂] at b
      have e : Real.sqrt 2 = 3 / 2 := by linarith
      rw [e] at hs
      norm_num at hs
    · have h := hr 0
      rw [h₀, h₁] at h
      have e : r = Real.sqrt 2 / 2 := by linarith
      subst r
      exact ⟨by rw [hr 2, h₂, mul_one], (p056_l16 x 2 _).mp ⟨h₀, hr⟩⟩
  · rintro ⟨_, f⟩
    refine ⟨by rw [f]; norm_num, by rw [f]; ring, ?_,
      Or.inr ⟨_, ((p056_l16 x 2 _).mpr f).2⟩⟩
    rw [f, div_pow, hs]
    norm_num

abbrev RootTwoGeometricPattern := exercise_2_2_5_c

theorem exercise_2_2_6 (x : RealSequence) (h₀ : x 0 = Real.sqrt 2)
    (h : ∀ n, x (n + 1) = Real.sqrt 2 + x n) (n : ℕ) :
    x n = (n + 1 : ℝ) * Real.sqrt 2 := by
  have hd : ArithmeticProgression x (Real.sqrt 2) := fun k => (h k).trans (add_comm _ _)
  rw [(p055_l44 x _ _).mp ⟨h₀, hd⟩ n]
  ring

abbrev RootTwoMultiples := exercise_2_2_6

theorem exercise_2_2_7 (x : RealSequence) (h₀ : x 0 = Real.sqrt 2)
    (h : ∀ n, x (n + 1) = Real.sqrt 2 * x n) (n : ℕ) :
    x n = Real.sqrt 2 ^ (n + 1) := by
  rw [(p056_l16 x (Real.sqrt 2) (Real.sqrt 2)).mp ⟨h₀, h⟩ n, pow_succ']

abbrev RootTwoPowers := exercise_2_2_7

theorem exercise_2_2_8 (x : RealSequence) (h₀ : x 0 = Real.sqrt 2)
    (h : ∀ n, x (n + 1) = Real.sqrt (2 + x n)) (n : ℕ) : x n < 2 := by
  induction n with
  | zero =>
    rw [h₀, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  | succ n ih =>
    rw [h n, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    linarith

abbrev NestedRadicalsBelowTwo := exercise_2_2_8

theorem exercise_2_2_9 (x : RealSequence) (h₀ : x 0 = Real.sqrt 2)
    (h : ∀ n, x (n + 1) = Real.sqrt (2 + x n)) (n : ℕ) : x n < x (n + 1) := by
  induction n with
  | zero =>
    rw [h 0, h₀]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_add_of_pos_right _ (Real.sqrt_pos.2 (by norm_num)))
  | succ n ih =>
    have hx : 0 ≤ x n := by
      cases n with
      | zero => rw [h₀]; exact Real.sqrt_nonneg _
      | succ k => rw [h k]; exact Real.sqrt_nonneg _
    rw [h (n + 1)]
    exact (h n).trans_lt (Real.sqrt_lt_sqrt (by linarith) (by linarith))

abbrev NestedRadicalsStrictStep := exercise_2_2_9

theorem note_2_2_10 (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) =
      (((1 + Real.sqrt 5) / 2) ^ (n + 1) - ((1 - Real.sqrt 5) / 2) ^ (n + 1)) /
        Real.sqrt 5 := by
  exact Real.coe_fib_eq (n + 1)

abbrev BinetWithShiftedIndex := note_2_2_10

theorem exercise_2_2_10 (f : RealSequence) (h₀ : f 0 = 1) (h₁ : f 1 = 1)
    (h : ∀ n, f (n + 2) = f n + f (n + 1)) (n : ℕ) :
    f n = (((1 + Real.sqrt 5) / 2) ^ (n + 1) - ((1 - Real.sqrt 5) / 2) ^ (n + 1)) /
      Real.sqrt 5 := by
  have hf (k : ℕ) : f k = (Nat.fib (k + 1) : ℝ) ∧ f (k + 1) = (Nat.fib (k + 2) : ℝ) := by
    induction k with
    | zero => simp [h₀, h₁, Nat.fib_two]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h k, ih.1, ih.2, Nat.fib_add_two (n := k + 1), Nat.cast_add]
  exact (hf n).1.trans (note_2_2_10 n)

abbrev FibonacciByInduction := exercise_2_2_10

end
end Bruckner.ElementaryRealAnalysis.Chapter02
