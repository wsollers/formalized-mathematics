import Tao.Analysis2.Chapter04.FirstPositiveSineZero
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Theorem 4.7.5 and Exercise 4.7.3 (PDF 104). Reduce a zero of
sine modulo its first positive zero. A quarter-turn then handles cosine. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem theorem_4_7_5_a (x : ℝ) :
    Real.cos (x+firstSineZero) = -Real.cos x ∧
    Real.sin (x+firstSineZero) = -Real.sin x ∧
    Real.cos (x+2*firstSineZero) = Real.cos x ∧
    Real.sin (x+2*firstSineZero) = Real.sin x := by
  have hc : Function.Antiperiodic Real.cos firstSineZero := by
    intro t
    rw [(theorem_4_7_2_d t _).1,p104_l06.2,p104_l10,mul_zero,sub_zero,mul_neg_one]
  have hs : Function.Antiperiodic Real.sin firstSineZero := by
    intro t
    rw [(theorem_4_7_2_d t _).2,p104_l06.2,p104_l10,mul_zero,add_zero,mul_neg_one]
  exact ⟨hc x,hs x,hc.periodic_two_mul x,hs.periodic_two_mul x⟩

abbrev HalfTurnAndFullTurn := theorem_4_7_5_a

theorem theorem_4_7_5_b (x : ℝ) :
    Real.sin x = 0 ↔ ∃ k : ℤ, x / firstSineZero = k := by
  have hp := p104_l06.1
  have ht : Function.Periodic (fun t => Real.sin t = 0) firstSineZero := by
    intro t
    simp only [(theorem_4_7_5_a t).2.1,neg_eq_zero]
  constructor
  · intro hx
    let k := ⌊x / firstSineZero⌋
    have h₁ : k * firstSineZero ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
    have h₂ : x < ((k:ℝ)+1) * firstSineZero :=
      (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    have h₃ : Real.sin (x - k * firstSineZero) = 0 := (ht.sub_int_mul_eq (x := x) k).mpr hx
    refine ⟨k,(div_eq_iff hp.ne').mpr ?_⟩
    exact h₁.eq_or_lt.elim Eq.symm (fun h =>
      ((p104_l07 ⟨sub_pos.mpr h,by linarith⟩).ne' h₃).elim)
  · rintro ⟨k,hk⟩
    rw [(div_eq_iff hp.ne').mp hk]
    exact (show (Real.sin (k * firstSineZero) = 0) = (Real.sin 0 = 0) by
      simpa using ht.int_mul k 0).mpr theorem_4_7_2_e.1

abbrev SineZerosIntegralTurns := theorem_4_7_5_b

theorem exercise_4_7_3_hint :
    Real.sin (firstSineZero/2) = 1 ∧ Real.cos (firstSineZero/2) = 0 ∧
      ∀ x : ℝ, Real.sin (x+firstSineZero/2) = Real.cos x := by
  have hp := p104_l07 (x := firstSineZero/2)
    ⟨half_pos p104_l06.1,half_lt_self p104_l06.1⟩
  have h := (theorem_4_7_2_d (firstSineZero/2) (firstSineZero/2)).2
  rw [add_halves,p104_l06.2,mul_comm (Real.cos _),← two_mul] at h
  have hx := (mul_eq_zero.mp h.symm).resolve_left (by norm_num : (2:ℝ) ≠ 0)
  have hc := (mul_eq_zero.mp hx).resolve_left hp.ne'
  have hs : Real.sin (firstSineZero/2) = 1 := by
    have ht := (theorem_4_7_2_a (firstSineZero/2)).1
    rw [hc] at ht
    nlinarith
  refine ⟨hs,hc,fun x => ?_⟩
  rw [(theorem_4_7_2_d x _).2,hs,hc,mul_zero,mul_one,zero_add]

abbrev QuarterTurnValues := exercise_4_7_3_hint

theorem theorem_4_7_5_c (x : ℝ) :
    Real.cos x = 0 ↔ ∃ k : ℤ, x / firstSineZero = (k:ℝ)+1/2 := by
  rw [← exercise_4_7_3_hint.2.2 x,theorem_4_7_5_b]
  have hp := p104_l06.1.ne'
  rw [add_div,div_right_comm,div_self hp]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k-1,by push_cast; linarith⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,by push_cast; linarith⟩

abbrev CosineZerosHalfIntegralTurns := theorem_4_7_5_c

abbrev exercise_4_7_3 := And.intro theorem_4_7_5_a (And.intro theorem_4_7_5_b theorem_4_7_5_c)
abbrev VerifyTrigonometricPeriod := exercise_4_7_3

/-- The independently constructed first zero coincides with Lean's π.
Use this bridge after the first-zero and periodicity arguments. -/
theorem firstSineZeroBridge : firstSineZero = Real.pi := by
  apply le_antisymm (csInf_le positiveZerosBoundedBelow ⟨Real.pi_pos,Real.sin_pi⟩)
  exact le_of_not_gt fun h => (Real.sin_pos_of_pos_of_lt_pi p104_l06.1 h).ne' p104_l06.2

end

end Tao.Analysis2.Chapter04
