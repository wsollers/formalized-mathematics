import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter23
variable {K : Subfield ℝ}

def p409_l29 (L : Subfield ℝ) : Prop := ∀ x : ℝ, x ^ 2 ∈ L → x ∈ L
abbrev ClosedUnderSquareRoots := @p409_l29

theorem p409_l28 (a b : ℝ) (ha : a ∈ K) (hb : b ∈ K) (_hne : b ≠ 0) :
    a + b ∈ K ∧ a - b ∈ K ∧ a * b ∈ K ∧ a / b ∈ K :=
  ⟨K.add_mem ha hb, K.sub_mem ha hb, K.mul_mem ha hb, K.div_mem ha hb⟩
abbrev ArithmeticOfConstructedLengths := @p409_l28

theorem p410_l32 {d n : ℕ} (hd : d ∣ 2 ^ n) : ∃ k ≤ n, d = 2 ^ k :=
  (Nat.dvd_prime_pow Nat.prime_two).mp hd
abbrev PowerOfTwoDivisor := @p410_l32

theorem p410_l34 (n : ℕ) : ¬ (3 : ℕ) ∣ 2 ^ n := fun h =>
  (by decide : ¬ (3 : ℕ) ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h)
abbrev CubicDegreeObstruction := @p410_l34

theorem exercise_23_5 (hK : p409_l29 K) (θ : ℝ) : Real.sin θ ∈ K ↔ Real.cos θ ∈ K := by
  constructor
  · intro hs
    apply hK
    rw [Real.cos_sq']
    exact K.sub_mem K.one_mem (K.pow_mem hs 2)
  · intro hc
    apply hK
    rw [Real.sin_sq]
    exact K.sub_mem K.one_mem (K.pow_mem hc 2)
abbrev SineAndCosineMembership := @exercise_23_5

theorem exercise_23_7 (hK : p409_l29 K) (θ : ℝ) : Real.cos (2 * θ) ∈ K ↔ Real.cos θ ∈ K := by
  have ht : (2 : ℝ) ∈ K := by simpa using K.add_mem K.one_mem K.one_mem
  rw [Real.cos_two_mul]
  constructor
  · intro h
    apply hK
    have hu := K.div_mem (K.add_mem h K.one_mem) ht
    rw [sub_add_cancel, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu
    exact hu
  · intro h
    exact K.sub_mem (K.mul_mem ht (K.pow_mem h 2)) K.one_mem
abbrev CosineDoublingMembership := @exercise_23_7

theorem p411_l07 (hπ : Transcendental ℚ Real.pi) (s : ℝ) (hs : IsAlgebraic ℚ s) : s ^ 2 ≠ Real.pi := by
  intro he
  have h : s ∈ algebraicClosure ℚ ℝ := mem_algebraicClosure_iff.mpr hs
  have hsq := (algebraicClosure ℚ ℝ).pow_mem h 2
  rw [he] at hsq
  exact hπ (mem_algebraicClosure_iff.mp hsq)
abbrev TranscendenceObstructsSquaring := @p411_l07

theorem supplement_23_5 {E : Type*} [Field E] [CharZero E] (a : E) (h : a ^ 2 + a + 1 = 0) :
    (5 * a ^ 2 + 2) / a = -2 + 3 * a := by
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at h
  apply (div_eq_iff ha).mpr
  calc
    5 * a ^ 2 + 2 = (-2 + 3 * a) * a + 2 * (a ^ 2 + a + 1) := by ring
    _ = (-2 + 3 * a) * a := by rw [h, mul_zero, add_zero]
abbrev SimplifyQuadraticExpression := @supplement_23_5

end Gallian.ContemporaryAbstractAlgebra.Chapter23
