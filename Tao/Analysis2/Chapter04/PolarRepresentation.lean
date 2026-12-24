import Tao.Analysis2.Chapter04.UnitCircleAngles

/-! Exercises 4.7.6–7 (PDF 105). Normalize by the modulus, use the
principal angle of Exercise 4.7.4, and apply the exponential law for
integer multiples to obtain de Moivre's identities. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Set

theorem exercise_4_7_6 {z : ℂ} (hz : z ≠ 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ioc (-firstSineZero) firstSineZero ∧
      z = p.1 * complexExp (I*p.2) := by
  have hp := (p099_l17 hz).1
  have hu : (z.im/‖z‖)^2 + (z.re/‖z‖)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,add_comm,← complexSquare,div_self (pow_ne_zero 2 hp.ne')]
  obtain ⟨θ,⟨hθ,hi,hr⟩,hunique⟩ := exercise_4_7_4 hu
  have he : z = (‖z‖:ℂ) * complexExp (I*θ) := by
    apply Complex.ext
    · rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,← (theorem_4_7_2_f_parts θ).1,
        ← hr,mul_div_cancel₀ _ hp.ne']
    · rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,← (theorem_4_7_2_f_parts θ).2,
        ← hi,mul_div_cancel₀ _ hp.ne']
  refine ⟨(‖z‖,θ),⟨hp,hθ,he⟩,?_⟩
  rintro ⟨r,α⟩ ⟨hr',hα,he'⟩
  change z = (r:ℂ) * complexExp (I*α) at he'
  have h := (exercise_4_7_5 hr' hp (he'.symm.trans he)).1
  change r = ‖z‖ at h
  subst r
  have hc := mul_left_cancel₀ (ofReal_ne_zero.mpr hp.ne') (he'.symm.trans he)
  refine Prod.ext rfl (hunique α ?_)
  refine ⟨hα,?_,?_⟩
  · rw [hi,(theorem_4_7_2_f_parts α).2,(theorem_4_7_2_f_parts θ).2,hc]
  · rw [hr,(theorem_4_7_2_f_parts α).1,(theorem_4_7_2_f_parts θ).1,hc]

abbrev UniquePolarRepresentation := @exercise_4_7_6

theorem complexExpNeg (z : ℂ) : complexExp (-z) = (complexExp z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← exercise_4_6_12_add,neg_add_cancel,complexExpZero]

theorem complexExpNatMul (n : ℕ) (z : ℂ) : complexExp (n*z) = complexExp z ^ n := by
  induction n with
  | zero => simp [complexExpZero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,exercise_4_6_12_add,ih,pow_succ]

theorem complexExpIntMul (n : ℤ) (z : ℂ) : complexExp (n*z) = complexExp z ^ n := by
  cases n with
  | ofNat n => simpa using complexExpNatMul n z
  | negSucc n => rw [Int.cast_negSucc,neg_mul,complexExpNeg,complexExpNatMul,zpow_negSucc]

theorem exercise_4_7_7 (θ : ℝ) (n : ℤ) :
    Real.cos (n*θ) = (((Real.cos θ:ℂ) + I*Real.sin θ)^n).re ∧
    Real.sin (n*θ) = (((Real.cos θ:ℂ) + I*Real.sin θ)^n).im := by
  rw [← (theorem_4_7_2_f θ).1,← complexExpIntMul,
    (theorem_4_7_2_f_parts (n*θ)).1,(theorem_4_7_2_f_parts (n*θ)).2,
    ofReal_mul,ofReal_intCast,mul_left_comm I (n:ℂ)]
  exact ⟨rfl,rfl⟩

abbrev DeMoivreIdentities := exercise_4_7_7

end

end Tao.Analysis2.Chapter04
