import Tao.Analysis2.Chapter05.PeriodicParabola
import Tao.Analysis2.Chapter05.TrigFourierCoefficients

/-! Exercise 5.5.2(a), PDF 123. Integrate twice by parts.
Only the boundary jump of the first derivative contributes. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex Set

variable {n : ℤ} {f g : ℝ → ℂ}

theorem transformParts (n : ℤ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    FourierTransform f n * angularFactor (-n:ℤ) =
      f 1 - f 0 - FourierTransform g n := by
  have hv := p113_l29 (-n)
  have hv' : Continuous (fun x => character (-n) x * angularFactor (-n:ℤ)) :=
    hv.2.mul continuous_const
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf.continuousOn hv.2.continuousOn (fun x _ => hd x)
    (fun x _ => harmonicDerivative ((-n:ℤ):ℝ) x) (hg.intervalIntegrable 0 1)
    (hv'.intervalIntegrable 0 1)
  have h₀ : character (-n) 0 = 1 := harmonicAtZero _
  have h₁ : character (-n) 1 = 1 := harmonicAtOne _
  simp_rw [← mul_assoc,intervalIntegral.integral_mul_const,h₀,h₁,mul_one] at he
  rw [transformIntegral hf,transformIntegral hg]
  exact he

def lineAsComplex (t : ℝ) := (descendingLine t:ℂ)

theorem lineContinuous : Continuous lineAsComplex := by
  unfold lineAsComplex descendingLine
  fun_prop

theorem lineDerivative (x : ℝ) : HasDerivAt lineAsComplex (-2) x := by
  simpa using! (descendingLineDerivative x).ofReal_comp

theorem lineTransform (hn : n ≠ 0) :
    FourierTransform lineAsComplex n * angularFactor (-n:ℤ) = -2 := by
  rw [transformParts n lineContinuous (g := fun _ => -2) continuous_const lineDerivative,
    show FourierTransform (fun _ => -2) n = 0 from
      (congrFun (fourierTransformExtension (constantInput (-2))) n).trans
        ((constantCoefficient (-2) n).trans (if_neg (Ne.symm hn)))]
  norm_num [lineAsComplex,descendingLine]

theorem quadraticTransform (hn : n ≠ 0) :
    FourierTransform periodicParabola n * angularFactor (-n:ℤ)^2 = -8 := by
  have hc : Continuous (fun t => lineAsComplex t ^ 2) := lineContinuous.pow 2
  have hg : Continuous (fun t => -4 * lineAsComplex t) := continuous_const.mul lineContinuous
  have hd (x : ℝ) : HasDerivAt (fun t => lineAsComplex t ^ 2) (-4 * lineAsComplex x) x := by
    convert! (lineDerivative x).pow 2 using 1
    norm_num
    ring
  have he : FourierTransform periodicParabola n =
      FourierTransform (fun t => lineAsComplex t ^ 2) n := by
    rw [transformIntegral parabolaContinuous.2,transformIntegral hc]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    simp only [parabolaFormula ht,ofReal_pow,lineAsComplex]
  have hu : FourierTransform (fun t => -4 * lineAsComplex t) n =
      -4 * FourierTransform lineAsComplex n := by
    rw [transformIntegral hg,transformIntegral lineContinuous,← intervalIntegral.integral_const_mul]
    simp_rw [mul_assoc]
  have ha : lineAsComplex 1 ^ 2 - lineAsComplex 0 ^ 2 = 0 := by
    norm_num [lineAsComplex,descendingLine]
  rw [he,sq,← mul_assoc,transformParts n hc hg hd,ha,hu]
  linear_combination 4 * lineTransform hn

theorem parabolaTransform (hn : n ≠ 0) :
    FourierTransform periodicParabola n = 2 / ((firstSineZero:ℂ)^2 * (n:ℂ)^2) := by
  have hp := ofReal_ne_zero.mpr p104_l06.1.ne'
  have hk : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : angularFactor (-n:ℤ)^2 = -4 * ((firstSineZero:ℂ)^2 * (n:ℂ)^2) := by
    unfold angularFactor
    rw [mul_pow,I_sq]
    push_cast
    ring
  have he := quadraticTransform hn
  rw [ha] at he
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hk))).mpr
  linear_combination -he / 4

theorem parabolaTrigCoefficients (k : ℕ) :
    cosineCoefficient periodicParabola (k+1) = 4 / ((firstSineZero:ℂ)^2 * ((k:ℂ)+1)^2) ∧
    sineCoefficient periodicParabola (k+1) = 0 := by
  have hn : ((k+1:ℕ):ℤ) ≠ 0 := by omega
  obtain ⟨hp,hm⟩ := trigCoefficients parabolaContinuous (k+1)
  rw [parabolaTransform hn,Int.cast_natCast,Nat.cast_add,Nat.cast_one] at hp
  rw [parabolaTransform (neg_ne_zero.mpr hn),Int.cast_neg,Int.cast_natCast,
    Nat.cast_add,Nat.cast_one,neg_sq] at hm
  constructor
  · linear_combination -(hp+hm)
  · apply mul_left_cancel₀ I_ne_zero
    rw [mul_zero]
    linear_combination hp-hm

end

end Tao.Analysis2.Chapter05
