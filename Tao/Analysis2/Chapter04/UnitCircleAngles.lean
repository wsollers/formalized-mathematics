import Tao.Analysis2.Chapter04.TrigonometricPeriod
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Exercises 4.7.4–5 (PDF 104–105). Obtain a point of the upper
semicircle by the intermediate value theorem. Reflect across the real
axis if the requested sine is negative. Use half-angles for uniqueness. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Complex Tao.Analysis1.Chapter09

variable {x y θ α r s : ℝ}

theorem unitAngleDeterminacy (hc : Real.cos θ = Real.cos α)
    (hs : Real.sin θ = Real.sin α) :
    ∃ k : ℤ, θ = α + 2 * firstSineZero * k := by
  have he : Real.cos (θ-α) = 1 := by
    rw [sub_eq_add_neg,(theorem_4_7_2_d θ (-α)).1,(theorem_4_7_2_c α).1,
      (theorem_4_7_2_c α).2,hc,hs]
    linarith [(theorem_4_7_2_a α).1]
  let t := (θ-α)/2
  have h := (theorem_4_7_2_d t t).1
  rw [show t+t=θ-α from add_halves _,he] at h
  have hz : Real.sin t = 0 := by nlinarith [(theorem_4_7_2_a t).1]
  obtain ⟨k,hk⟩ := (theorem_4_7_5_b t).mp hz
  have heq := (div_eq_iff p104_l06.1.ne').mp hk
  unfold t at heq
  exact ⟨k,by linarith⟩

theorem principalAngleUnique (hθ : θ ∈ Ioc (-firstSineZero) firstSineZero)
    (hα : α ∈ Ioc (-firstSineZero) firstSineZero)
    (hc : Real.cos θ = Real.cos α) (hs : Real.sin θ = Real.sin α) : θ = α := by
  obtain ⟨k,hk⟩ := unitAngleDeterminacy hc hs
  have hp := p104_l06.1
  rcases lt_trichotomy k 0 with h|h|h
  · have ht : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left ht hp.le,hθ.1,hα.2]
  · simpa [h] using hk
  · have ht : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left ht hp.le,hα.1,hθ.2]

theorem exercise_4_7_4 (h : x^2 + y^2 = 1) :
    ∃! θ : ℝ, θ ∈ Ioc (-firstSineZero) firstSineZero ∧ x = Real.sin θ ∧ y = Real.cos θ := by
  have hp := p104_l06.1
  have hu : Real.cos firstSineZero ≤ y := by rw [p104_l10]; nlinarith [sq_nonneg x]
  have hv : y ≤ Real.cos 0 := by rw [theorem_4_7_2_e.2]; nlinarith [sq_nonneg x]
  obtain ⟨t,ht,hc⟩ := theorem_9_7_1 hp p103_l16.2.1.continuousOn (.inr ⟨hu,hv⟩)
  have hn : 0 ≤ Real.sin t := by
    rcases ht.1.eq_or_lt with he|he
    · rw [← he,theorem_4_7_2_e.1]
    rcases ht.2.eq_or_lt with he'|he'
    · rw [he',p104_l06.2]
    exact (p104_l07 ⟨he,he'⟩).le
  have hs := (theorem_4_7_2_a t).1
  rw [hc] at hs
  have hθ : ∃ θ : ℝ, θ ∈ Ioc (-firstSineZero) firstSineZero ∧
      x = Real.sin θ ∧ y = Real.cos θ := by
    rcases le_or_gt 0 x with hx|hx
    · exact ⟨t,⟨by linarith [ht.1],ht.2⟩,by nlinarith,hc.symm⟩
    · have he : x = -Real.sin t := by nlinarith
      have hl : t ≠ firstSineZero := by
        intro heq
        rw [heq,p104_l06.2,neg_zero] at he
        exact hx.ne he
      exact ⟨-t,⟨neg_lt_neg (ht.2.lt_of_ne hl),by linarith [ht.1]⟩,
        he.trans (theorem_4_7_2_c t).1.symm,hc.symm.trans (theorem_4_7_2_c t).2.symm⟩
  obtain ⟨θ,hθ,hx,hy⟩ := hθ
  exact ⟨θ,⟨hθ,hx,hy⟩,fun α hα => principalAngleUnique hα.1 hθ
    (hα.2.2.symm.trans hy) (hα.2.1.symm.trans hx)⟩

abbrev PrincipalUnitCircleAngle := @exercise_4_7_4

theorem normImaginaryExp (x : ℝ) : ‖complexExp (I*x)‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
  rw [complexSquare,← (theorem_4_7_2_f_parts x).1,← (theorem_4_7_2_f_parts x).2,
    add_comm,(theorem_4_7_2_a x).1,one_pow]

theorem exercise_4_7_5 (hr : 0 < r) (hs : 0 < s)
    (he : (r:ℂ) * complexExp (I*θ) = (s:ℂ) * complexExp (I*α)) :
    r = s ∧ ∃ k : ℤ, θ = α + 2 * firstSineZero * k := by
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_mul,norm_mul,normImaginaryExp,normImaginaryExp,mul_one,mul_one,
    p098_l46,p098_l46,abs_of_pos hr,abs_of_pos hs] at hn
  subst s
  have h := mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') he
  refine ⟨rfl,unitAngleDeterminacy ?_ ?_⟩
  · rw [(theorem_4_7_2_f_parts θ).1,(theorem_4_7_2_f_parts α).1,h]
  · rw [(theorem_4_7_2_f_parts θ).2,(theorem_4_7_2_f_parts α).2,h]

abbrev PolarEquality := @exercise_4_7_5

end

end Tao.Analysis2.Chapter04
