import Tao.Analysis2.Chapter04.ComplexAbsoluteValue
import Mathlib.Tactic.FieldSimp

/-! Definition 4.6.12 and Exercises 4.6.7–8 (PDF 99, 101).
The source leaves division by zero undefined. Both source operations
carry proofs of nonvanishing. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex
open scoped ComplexConjugate

variable {z w : ℂ}

def definition_4_6_12 (z : ℂ) (_hz : z ≠ 0) : ℂ := (((‖z‖^2)⁻¹:ℝ):ℂ) * conj z

abbrev complexReciprocal := definition_4_6_12

theorem p099_l17 (hz : z ≠ 0) : 0 < ‖z‖ ∧ 0 < (‖z‖^2)⁻¹ := by
  have hp := lt_of_le_of_ne (lemma_4_6_11_zero z).1
    (Ne.symm (fun h => hz ((lemma_4_6_11_zero z).2.mp h)))
  exact ⟨hp,by positivity⟩

abbrev ComplexReciprocalScalePositive := @p099_l17

theorem p099_l24 (hz : z ≠ 0) :
    z * complexReciprocal z hz = 1 ∧ complexReciprocal z hz * z = 1 := by
  have hh := (p099_l17 hz).1.ne'
  rw [mul_comm (complexReciprocal z hz),complexReciprocal,definition_4_6_12,
    mul_left_comm,(lemma_4_6_11_square z).1,← ofReal_mul,inv_mul_cancel₀ (pow_ne_zero 2 hh),
    ofReal_one]
  exact ⟨rfl,rfl⟩

abbrev ComplexReciprocalLaw := @p099_l24

theorem complexReciprocalBridge (hz : z ≠ 0) : complexReciprocal z hz = z⁻¹ :=
  eq_inv_of_mul_eq_one_left (p099_l24 hz).2

theorem p099_l19 : ∃ h : (1+2*I:ℂ) ≠ 0,
    complexReciprocal (1+2*I) h = 1/5 - (2/5)*I := by
  refine ⟨by norm_num [Complex.ext_iff],?_⟩
  rw [complexReciprocal,definition_4_6_12,complexSquare]
  apply Complex.ext <;> norm_num

abbrev ComplexReciprocalExample := p099_l19

def p099_l26 (z w : ℂ) (hw : w ≠ 0) := z * complexReciprocal w hw

abbrev complexQuotient := p099_l26

theorem complexQuotientBridge (z : ℂ) (hw : w ≠ 0) : complexQuotient z w hw = z/w := by
  rw [complexQuotient,p099_l26,complexReciprocalBridge,div_eq_mul_inv]

theorem exercise_4_6_7 (z : ℂ) (hw : w ≠ 0) : ‖z/w‖ = ‖z‖ / ‖w‖ := by
  rw [eq_div_iff (p099_l17 hw).1.ne',← (lemma_4_6_11_mul _ _).1,div_mul_cancel₀ _ hw]

abbrev ComplexQuotientModulus := @exercise_4_6_7

theorem exercise_4_6_8 (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z+w‖ = ‖z‖ + ‖w‖ ↔ ∃ c : ℝ, 0 < c ∧ z = c * w := by
  constructor
  · intro h
    have hs := complexSumSquare z w
    rw [h] at hs
    have hr : (z * conj w).re = ‖z‖ * ‖w‖ := by
      simp only [add_re,mul_re,conj_re,conj_im] at hs ⊢
      linarith
    have hq := complexSquare (z * conj w)
    rw [(lemma_4_6_11_mul _ _).1,(lemma_4_6_11_mul w z).2,hr] at hq
    have he : z * conj w = ((‖z‖ * ‖w‖ : ℝ):ℂ) := by
      apply Complex.ext
      · exact hr
      · rw [ofReal_im]
        nlinarith
    have hp := (p099_l17 hw).1
    refine ⟨‖z‖ / ‖w‖,div_pos (p099_l17 hz).1 hp,?_⟩
    apply mul_right_cancel₀ (show conj w ≠ 0 by simpa using hw)
    rw [he,mul_assoc,(lemma_4_6_11_square w).1,← ofReal_mul]
    congr 1
    field_simp
  · rintro ⟨c,hc,rfl⟩
    rw [← add_one_mul,(lemma_4_6_11_mul _ _).1,(lemma_4_6_11_mul _ _).1,
      ← ofReal_one,← ofReal_add,p098_l46,p098_l46,abs_of_pos hc,abs_of_pos (by positivity)]
    ring

abbrev ComplexTriangleEquality := @exercise_4_6_8

end

end Tao.Analysis2.Chapter04
