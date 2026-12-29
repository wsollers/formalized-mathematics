import Tao.Analysis2.Chapter05.PeriodicInnerProduct

/-! The extension of the norm on PDF 111 used for the square wave
and other applications. On continuous periodic functions it equals
the root mean square given by the Darboux areas. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

variable {f : ℝ → ℂ}

/-- The extended norm used for the discontinuous square wave. -/
def PeriodicNorm (f : ℝ → ℂ) := Real.sqrt (PeriodicInner f f).re

theorem periodicNormExtension (f : ContinuousPeriodicFunction) :
    PeriodicNorm f.val = ContinuousPeriodicNorm f := by
  rw [PeriodicNorm, periodicInnerExtension f f]
  rfl

theorem meanSquareDistanceExtension (f g : PeriodicMap) :
    MeanSquareDistance f g = PeriodicNorm (values f - values g) :=
  (periodicNormExtension ⟨values f - values g, differenceContinuous f g⟩).symm

theorem extendedNormLeSup (periodic : ContinuousPeriodic f) :
    0 ≤ PeriodicNorm f ∧ PeriodicNorm f ≤ PeriodicSup f := by
  rw [periodicNormExtension ⟨f, periodic⟩]
  exact p111_l70 periodic

theorem extendedNormFormula (periodic : ContinuousPeriodic f) :
    PeriodicNorm f = Real.sqrt (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ∧
    PeriodicNorm f ^ 2 = squareIntegral f ∧
    PeriodicInner f f = ((PeriodicNorm f ^ 2 : ℝ) : ℂ) := by
  rw [periodicNormExtension ⟨f, periodic⟩, periodicInnerExtension ⟨f, periodic⟩ ⟨f, periodic⟩]
  exact p111_l33 periodic

/-- Nonnegativity also holds for the extension to arbitrary functions. -/
theorem extendedNormNonneg (f : ℝ → ℂ) : 0 ≤ PeriodicNorm f := Real.sqrt_nonneg _

theorem harmonicNorm (n : ℤ) : PeriodicNorm (harmonic n) = 1 :=
  (periodicNormExtension ⟨harmonic n, (p109_l17 n).2.2⟩).trans (continuousHarmonicNorm n)

end

end Tao.Analysis2.Chapter05
