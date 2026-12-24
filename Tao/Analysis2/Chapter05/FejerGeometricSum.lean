import Tao.Analysis2.Chapter05.FejerKernel

/-! Exercise 5.4.3 (PDF 118, 120). Multiply a geometric sum by
the first character minus one. Factoring the exponentials at half
angles gives the sine quotient wherever the argument is nonintegral. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex

theorem geometricTelescoping (N : ℕ) (x : ℝ) :
    characterSum N x * (character 1 x - 1) = character N x - 1 := by
  induction N with
  | zero => simp [characterSum,characterZero]
  | succ N ih =>
    rw [characterSum,Finset.sum_range_succ,add_mul]
    rw [characterSum] at ih
    rw [ih,Nat.cast_succ,characterAdd,Pi.mul_apply]
    ring

theorem halfAngleFactor (n : ℤ) (x : ℝ) :
    character n x - 1 = imaginaryExp (firstSineZero*n*x) *
      (2*I*Real.sin (firstSineZero*n*x)) := by
  let y := firstSineZero*n*x
  have he : 2*I*Real.sin y = complexExp (I*y) - complexExp (-(I*y)) := by
    rw [(theorem_4_7_2_f y).1,(theorem_4_7_2_f y).2]
    ring
  have ha : angle n x = y+y := by unfold angle y; ring
  change harmonic n x - 1 = imaginaryExp y * (2*I*Real.sin y)
  rw [he,harmonic,ha,imaginaryExp,imaginaryExp,mul_sub,← exercise_4_6_12_add,
    ← exercise_4_6_12_add,add_neg_cancel,complexExpZero,ofReal_add,mul_add]

theorem nonintegralSine {x : ℝ} (hx : ¬∃ k : ℤ, x = k) :
    Real.sin (firstSineZero*x) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := (theorem_4_7_5_b _).mp h
  rw [mul_comm,mul_div_cancel_right₀ _ p104_l06.1.ne'] at hk
  exact hx ⟨k,hk⟩

theorem nonintegralCharacter {x : ℝ} (hx : ¬∃ k : ℤ, x = k) :
    character 1 x - 1 ≠ 0 := by
  rw [halfAngleFactor,Int.cast_one,mul_one]
  have hn : imaginaryExp (firstSineZero*x) ≠ 0 := by
    intro he
    have hh := normImaginaryExp (firstSineZero*x)
    change ‖imaginaryExp (firstSineZero*x)‖ = 1 at hh
    rw [he,norm_zero] at hh
    exact zero_ne_one hh
  exact mul_ne_zero hn (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (ofReal_ne_zero.mpr (nonintegralSine hx)))

theorem p118_l21 (N : ℕ) {x : ℝ} (hx : ¬∃ k : ℤ, x = k) :
    characterSum N x = (character N x - character 0 x) / (character 1 x - character 0 x) := by
  rw [characterZero,Pi.one_apply,eq_div_iff (nonintegralCharacter hx),geometricTelescoping]

abbrev FiniteGeometricCharacterSum := @p118_l21

theorem p118_l27 (N : ℕ) {x : ℝ} (hx : ¬∃ k : ℤ, x = k) :
    characterSum N x = imaginaryExp (firstSineZero*((N:ℝ)-1)*x) *
      Real.sin (firstSineZero*N*x) / Real.sin (firstSineZero*x) := by
  have hs : (Real.sin (firstSineZero*x):ℂ) ≠ 0 := ofReal_ne_zero.mpr (nonintegralSine hx)
  have he : imaginaryExp (firstSineZero*((N:ℝ)-1)*x) * imaginaryExp (firstSineZero*x) =
      imaginaryExp (firstSineZero*N*x) := by
    unfold imaginaryExp
    rw [← exercise_4_6_12_add]
    congr 1
    push_cast
    ring
  rw [p118_l21 N hx,characterZero,Pi.one_apply,
    div_eq_div_iff (nonintegralCharacter hx) hs,halfAngleFactor,halfAngleFactor,Int.cast_one,
    mul_one,Int.cast_natCast,← he]
  ring

abbrev CharacterSumBySines := @p118_l27

theorem p118_l30 {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : ¬∃ k : ℤ, x = k) :
    (FejerKernel N x).re =
      Real.sin (firstSineZero*N*x)^2 / (N*Real.sin (firstSineZero*x)^2) := by
  rw [p118_l04 hN,Complex.ofReal_re,p118_l27 N hx,norm_div,norm_mul,imaginaryExp,
    normImaginaryExp,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,div_pow,sq_abs,sq_abs,div_mul_eq_div_div_swap]

abbrev FejerKernelSineQuotient := @p118_l30

end

end Tao.Analysis2.Chapter05
