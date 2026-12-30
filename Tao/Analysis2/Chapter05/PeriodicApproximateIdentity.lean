import Tao.Analysis2.Chapter05.ComplexArea

/-! Definition 5.4.5, PDF 117. The inequalities require real
nonnegative values. The strict upper bound includes both ends
of the region δ ≤ |x| ≤ 1−δ. -/

namespace Tao.Analysis2.Chapter05

def definition_5_4_5 (ε δ : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 / 2 ∧ ContinuousPeriodic f ∧
    (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧ ComplexArea 0 1 f 1 ∧
    ∀ x, δ ≤ |x| → |x| ≤ 1 - δ → (f x).re < ε

abbrev PeriodicApproximateIdentity := definition_5_4_5

variable {P : ℝ → ℂ} {ε δ : ℝ}

theorem kernelContinuous (kernel : PeriodicApproximateIdentity ε δ P) :
    ContinuousPeriodic P := kernel.2.2.2.1

theorem kernelNonneg (kernel : PeriodicApproximateIdentity ε δ P) (x : ℝ) : 0 ≤ (P x).re :=
  (kernel.2.2.2.2.1 x).2

theorem kernelNorm (kernel : PeriodicApproximateIdentity ε δ P) (x : ℝ) : ‖P x‖ = (P x).re := by
  have realValue : P x = ((P x).re : ℂ) := Complex.ext rfl (kernel.2.2.2.2.1 x).1
  exact (congrArg (fun z : ℂ => ‖z‖) realValue).trans
    (Complex.norm_of_nonneg (kernelNonneg kernel x))

theorem kernelComplexMass (kernel : PeriodicApproximateIdentity ε δ P) :
    (∫ y in (0 : ℝ)..1, P y) = 1 :=
  (continuousComplexArea zero_le_one (kernelContinuous kernel).2).unique kernel.2.2.2.2.2.1

theorem kernelMass (kernel : PeriodicApproximateIdentity ε δ P) :
    (∫ y in (0 : ℝ)..1, (P y).re) = 1 := by
  have realArea := kernel.2.2.2.2.2.1.1
  rw [Chapter03.ClosedIntervalArea, if_pos zero_le_one, Complex.one_re] at realArea
  have continuous := Complex.continuous_re.comp (kernelContinuous kernel).2
  exact (continuousComponentArea zero_le_one continuous).lower.unique realArea.lower

end Tao.Analysis2.Chapter05
