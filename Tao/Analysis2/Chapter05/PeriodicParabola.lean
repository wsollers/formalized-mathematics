import Tao.Analysis2.Chapter05.ContinuousFourierDerivative
import Tao.Analysis2.Chapter05.TentProfiles

/-! Exercise 5.5.2 (PDF 123). The periodic extension glues
continuously at the ends. Integrate the quadratic to obtain its
constant coefficient. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Chapter04 Complex Set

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
  have closed : ClosedIntervalArea (fun t => descendingLine t ^ n) 0 1
      (∫ t in (0:ℝ)..1, descendingLine t ^ n) := by
    rw [ClosedIntervalArea, if_pos zero_le_one]
    exact continuousComponentArea zero_le_one hc
  rw [componentEndDifference zero_le_one closed
    (fun x hx => ⟨segmentAccumulation zero_lt_one hx, (hd x).hasDerivWithinAt⟩)]
  norm_num [descendingLine]
  ring

/-- On the basic interval the derivative of the parabola is a
multiple of a nonperiodic line. Allow unequal endpoint values here. -/
def unitCoefficient (f : ℝ → ℂ) (n : ℤ) :=
  complexDarbouxIntegral 0 1 (fun t => f t * character (-n) t)

theorem unitCoefficientArea {f : ℝ → ℂ} (continuous : Continuous f) (n : ℤ) :
    ComplexArea 0 1 (fun t => f t * character (-n) t) (unitCoefficient f n) := by
  have product : Continuous (fun t => f t * character (-n) t) :=
    continuous.mul (p113_l29 (-n)).2
  have area := continuousComplexArea zero_le_one product
  rw [unitCoefficient, area.value]
  exact area

theorem unitCoefficientAgreement (f : ContinuousPeriodicFunction) (n : ℤ) :
    unitCoefficient f.val n = ContinuousFourierTransform f n :=
  (fourierCharacterArea f n).value

def parabolaInput : ContinuousPeriodicFunction := ⟨periodicParabola, parabolaContinuous⟩

theorem parabolaConstant : ContinuousFourierTransform parabolaInput 0 = 1/3 := by
  have area := fourierCharacterArea parabolaInput 0
  rw [neg_zero, characterZero] at area
  have continuous : Continuous (fun t => periodicParabola t * (1 : ℝ → ℂ) t) :=
    parabolaContinuous.2.mul continuous_const
  rw [area.unique (continuousComplexArea zero_le_one continuous)]
  have he : EqOn (fun t => parabolaInput.val t * (1 : ℝ → ℂ) t)
      (fun t => ((descendingLine t ^ 2:ℝ):ℂ)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only [parabolaInput]
    rw [Pi.one_apply,mul_one,parabolaFormula ht]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_ofReal,descendingPowerIntegral]
  norm_num

end

end Tao.Analysis2.Chapter05
