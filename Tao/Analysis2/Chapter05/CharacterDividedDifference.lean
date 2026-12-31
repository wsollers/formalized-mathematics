import Tao.Analysis2.Chapter05.ContinuousPlancherel

/-! Remark 5.5.2 (PDF 121). Supplied proof of the differentiable
case. Divide the change in the input by the change in the first
character, filling the removable singularity and its integer translates
with the ratio of the derivatives. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Set Filter Topology Complex
open scoped Classical

variable {f : ℝ → ℂ} {x y : ℝ} {a : ℂ}

theorem characterTranslate (n : ℤ) (x y : ℝ) :
    character n (x+y) = character n x * character n y := by
  unfold character definition_5_3_1 harmonic imaginaryExp angle
  rw [← exercise_4_6_12_add]
  congr 1
  push_cast
  ring

theorem characterUnitNorm (n : ℤ) (x : ℝ) : ‖character n x‖ = 1 :=
  normImaginaryExp _

theorem characterLevel (he : character 1 y = character 1 x) : ∃ k : ℤ, y = x+k := by
  by_contra h
  have hn : ¬∃ k : ℤ, y-x = k := by
    rintro ⟨k,hk⟩
    exact h ⟨k,by linarith⟩
  have h₁ := characterTranslate 1 x (y-x)
  rw [show x+(y-x) = y by ring,he] at h₁
  have h₂ : character 1 x ≠ 0 := norm_ne_zero_iff.mp (by rw [characterUnitNorm]; exact one_ne_zero)
  exact nonintegralCharacter hn (sub_eq_zero.mpr
    (mul_left_cancel₀ h₂ (h₁.symm.trans (mul_one _).symm)))

def firstDerivative (x : ℝ) := character 1 x * angularFactor 1

theorem firstDerivativeRule (x : ℝ) :
    HasDerivAt (character 1) (firstDerivative x) x := by
  unfold firstDerivative character definition_5_3_1
  rw [Int.cast_one]
  exact harmonicDerivative ..

theorem firstDerivativeNonzero (x : ℝ) : firstDerivative x ≠ 0 := by
  apply mul_ne_zero (norm_ne_zero_iff.mp (by rw [characterUnitNorm]; exact one_ne_zero))
  rw [angularFactor,ofReal_one,mul_one]
  exact mul_ne_zero I_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr p104_l06.1.ne'))

def characterQuotient (f : ℝ → ℂ) (x : ℝ) (a : ℂ) (y : ℝ) : ℂ :=
  if character 1 y = character 1 x then a / firstDerivative x
  else (f y - f x) / (character 1 y - character 1 x)

theorem characterQuotientPeriodic (hf : ContinuousPeriodic f) (x : ℝ) (a : ℂ) :
    Periodic 1 (characterQuotient f x a) := by
  refine ⟨zero_lt_one,fun y => ?_⟩
  unfold characterQuotient
  rw [(p113_l29 1).1.2,hf.1.2]

theorem quotientContinuousAtBase (hd : HasDerivAt f a x) :
    ContinuousAt (characterQuotient f x a) x := by
  rw [continuousAt_iff_punctured_nhds,show characterQuotient f x a x =
    a / firstDerivative x by simp [characterQuotient]]
  have ht := hd.tendsto_slope.div (firstDerivativeRule x).tendsto_slope (firstDerivativeNonzero x)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x zero_lt_one)] with y hy hb
  have hn : y ≠ x := hy
  have he : character 1 y ≠ character 1 x := by
    intro h
    obtain ⟨k,hk⟩ := characterLevel h
    rw [Metric.mem_ball,Real.dist_eq,hk,add_sub_cancel_left] at hb
    have hv : |k| < 1 := by exact_mod_cast hb
    rw [abs_lt] at hv
    rw [show k = 0 by omega,Int.cast_zero,add_zero] at hk
    exact hn hk
  rw [characterQuotient,if_neg he,Pi.div_apply,slope_def_module,slope_def_module,real_smul,real_smul]
  exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hn)))

theorem characterQuotientContinuous (hf : ContinuousPeriodic f) (hd : HasDerivAt f a x) :
    ContinuousPeriodic (characterQuotient f x a) := by
  have hp := characterQuotientPeriodic hf x a
  refine ⟨hp,continuous_iff_continuousAt.mpr (fun y => ?_)⟩
  by_cases he : character 1 y = character 1 x
  · obtain ⟨k,hk⟩ := characterLevel he
    have hv : ContinuousAt (characterQuotient f x a) (y + ((-k:ℤ):ℝ)) := by
      rw [hk,Int.cast_neg,add_neg_cancel_right]
      exact quotientContinuousAtBase hd
    have hh : ContinuousAt (characterQuotient f x a ∘ fun t => t + ((-k:ℤ):ℝ)) y :=
      ContinuousAt.comp hv (continuous_id.add continuous_const).continuousAt
    rwa [show (characterQuotient f x a ∘ fun t => t + ((-k:ℤ):ℝ)) = characterQuotient f x a
      from funext (p108_l29 hp _)] at hh
  · have hc := (p113_l29 1).2
    have hu : ContinuousAt (fun t => (f t - f x) / (character 1 t - character 1 x)) y :=
      (hf.2.continuousAt.sub continuousAt_const).div
        (hc.continuousAt.sub continuousAt_const) (sub_ne_zero.mpr he)
    apply hu.congr
    filter_upwards [hc.continuousAt.eventually_ne he] with z hz
    exact (if_neg hz).symm

theorem characterQuotientIdentity (hf : ContinuousPeriodic f) (x y : ℝ) (a : ℂ) :
    f y - f x = (character 1 y - character 1 x) * characterQuotient f x a y := by
  unfold characterQuotient
  split
  next he =>
    obtain ⟨k,hk⟩ := characterLevel he
    rw [he,sub_self,zero_mul,hk,p108_l29 hf.1,sub_self]
  next he => exact (mul_div_cancel₀ _ (sub_ne_zero.mpr he)).symm

end

end Tao.Analysis2.Chapter05
