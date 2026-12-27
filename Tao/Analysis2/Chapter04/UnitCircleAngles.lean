import Tao.Analysis2.Chapter04.TrigonometricPeriod

/-! Exercises 4.7.4–5 (PDF 104–105). Obtain a point of the upper
semicircle by the intermediate value theorem. Reflect across the real
axis if the requested sine is negative. Use half-angles for uniqueness. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Complex

variable {x y θ α r s : ℝ}

/-- Equal components force the cosine of the difference to be one.
The sine of the half-difference vanishes, so it is a multiple of π. -/
theorem unitAngleDeterminacy (sameCosine : Real.cos θ = Real.cos α)
    (sameSine : Real.sin θ = Real.sin α) :
    ∃ k : ℤ, θ = α + 2 * firstSineZero * k := by
  have difference : Real.cos (θ-α) = 1 := by
    rw [sub_eq_add_neg, (theorem_4_7_2_d θ (-α)).1, (theorem_4_7_2_c α).1,
      (theorem_4_7_2_c α).2, sameCosine, sameSine]
    linarith [(theorem_4_7_2_a α).1]
  let t := (θ-α)/2
  have doubleAngle := (theorem_4_7_2_d t t).1
  rw [show t+t = θ-α from add_halves _, difference] at doubleAngle
  have root : Real.sin t = 0 := by nlinarith [(theorem_4_7_2_a t).1]
  obtain ⟨k, multiple⟩ := (theorem_4_7_5_b t).mp root
  have equality := (div_eq_iff p104_l06.1.ne').mp multiple
  unfold t at equality
  exact ⟨k, by linarith⟩

theorem principalAngleUnique (first : θ ∈ Ioc (-firstSineZero) firstSineZero)
    (second : α ∈ Ioc (-firstSineZero) firstSineZero)
    (sameCosine : Real.cos θ = Real.cos α) (sameSine : Real.sin θ = Real.sin α) : θ = α := by
  obtain ⟨k, difference⟩ := unitAngleDeterminacy sameCosine sameSine
  have positive := p104_l06.1
  rcases lt_trichotomy k 0 with negative | zero | positiveIndex
  · have bound : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left bound positive.le, first.1, second.2]
  · simpa [zero] using difference
  · have bound : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left bound positive.le, second.1, first.2]

theorem exercise_4_7_4 (unit : x^2 + y^2 = 1) :
    ∃! θ : ℝ, θ ∈ Ioc (-firstSineZero) firstSineZero ∧ x = Real.sin θ ∧ y = Real.cos θ := by
  have positive := p104_l06.1
  have lower : Real.cos firstSineZero ≤ y := by rw [p104_l10]; nlinarith [sq_nonneg x]
  have upper : y ≤ Real.cos 0 := by rw [theorem_4_7_2_e.2]; nlinarith [sq_nonneg x]
  obtain ⟨t, inside, cosine⟩ := intermediateValueOnSegment positive.le p103_l16.2.1
    (.inr ⟨lower, upper⟩)
  have nonnegative : 0 ≤ Real.sin t := by
    rcases inside.1.eq_or_lt with origin | aboveZero
    · rw [← origin, theorem_4_7_2_e.1]
    rcases inside.2.eq_or_lt with endpoint | belowPi
    · rw [endpoint, p104_l06.2]
    exact (p104_l07 ⟨aboveZero, belowPi⟩).le
  have circle := (theorem_4_7_2_a t).1
  rw [cosine] at circle
  have angle : ∃ θ : ℝ, θ ∈ Ioc (-firstSineZero) firstSineZero ∧
      x = Real.sin θ ∧ y = Real.cos θ := by
    rcases le_or_gt 0 x with nonnegativeX | negativeX
    · exact ⟨t, ⟨by linarith [inside.1], inside.2⟩, by nlinarith, cosine.symm⟩
    · have reflected : x = -Real.sin t := by nlinarith
      -- Reflection cannot give the excluded endpoint −π when x is negative.
      have belowPi : t < firstSineZero := inside.2.lt_of_ne (fun endpoint => by
        rw [endpoint, p104_l06.2, neg_zero] at reflected
        exact negativeX.ne reflected)
      exact ⟨-t, ⟨neg_lt_neg belowPi, by linarith [inside.1]⟩,
        reflected.trans (theorem_4_7_2_c t).1.symm, cosine.symm.trans (theorem_4_7_2_c t).2.symm⟩
  obtain ⟨θ, principal, sineValue, cosineValue⟩ := angle
  refine ⟨θ, ⟨principal, sineValue, cosineValue⟩, ?_⟩
  rintro α ⟨other, sine, cosine⟩
  exact principalAngleUnique other principal (cosine.symm.trans cosineValue)
    (sine.symm.trans sineValue)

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
