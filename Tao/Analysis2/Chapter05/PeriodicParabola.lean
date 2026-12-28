import Tao.Analysis2.Chapter05.FourierDerivative

/-! Exercise 5.5.2 (PDF 123). The periodic extension glues
continuously at the ends. Integrate the quadratic and its square
to obtain the constant coefficient and total energy. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex Set

def descendingLine (t : ℝ) := 1 - 2*t

def periodicParabola := periodize (fun t => ((descendingLine t ^ 2:ℝ):ℂ))

theorem parabolaEnds : ((descendingLine 0 ^ 2:ℝ):ℂ) = ((descendingLine 1 ^ 2:ℝ):ℂ) := by
  norm_num [descendingLine]

theorem parabolaContinuous : ContinuousPeriodic periodicParabola := by
  apply periodizeContinuous parabolaEnds
  unfold descendingLine
  fun_prop

theorem parabolaFormula {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    periodicParabola t = ((descendingLine t ^ 2:ℝ):ℂ) :=
  periodizeOnClosed (f := fun t => ((descendingLine t ^ 2:ℝ):ℂ)) parabolaEnds ht

theorem descendingLineDerivative (t : ℝ) : HasDerivAt descendingLine (-2) t := by
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul 2).const_sub 1)

theorem descendingPowerIntegral (n : ℕ) :
    (∫ t in (0:ℝ)..1, descendingLine t ^ n) =
      ((1:ℝ)-(-1)^(n+1))/(2*(n+1)) := by
  have hd (x : ℝ) : HasDerivAt (fun t => -(descendingLine t ^ (n+1))/(2*(n+1)))
      (descendingLine x ^ n) x := by
    have h := (((descendingLineDerivative x).pow (n+1)).neg).div_const (2*(n+1:ℝ))
    rw [Nat.cast_succ,Nat.add_sub_cancel] at h
    convert! h using 1
    field_simp
  have hc : Continuous (fun t => descendingLine t ^ n) := by unfold descendingLine; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  norm_num [descendingLine]
  ring

theorem parabolaConstant : FourierTransform periodicParabola 0 = 1/3 := by
  rw [transformIntegral parabolaContinuous.2,neg_zero,characterZero]
  have he : EqOn (fun t => periodicParabola t * (1 : ℝ → ℂ) t)
      (fun t => ((descendingLine t ^ 2:ℝ):ℂ)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [Pi.one_apply,mul_one,parabolaFormula ht]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_ofReal,descendingPowerIntegral]
  norm_num

theorem parabolaEnergy : PeriodicNorm periodicParabola ^ 2 = 1/5 := by
  have he : EqOn (fun t => ‖periodicParabola t‖^2) (fun t => descendingLine t ^ 4)
      (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [parabolaFormula ht,norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [(extendedNormFormula parabolaContinuous).2.1,squareIntegral,intervalIntegral.integral_congr he,
    descendingPowerIntegral]
  norm_num

end

end Tao.Analysis2.Chapter05
