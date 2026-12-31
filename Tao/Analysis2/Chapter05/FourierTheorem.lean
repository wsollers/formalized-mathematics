import Tao.Analysis2.Chapter05.FiniteFourierInversion
import Tao.Analysis2.Chapter05.FourierProjection

/-! Theorem 5.5.1 (PDF 120). The Fourier residual is orthogonal
to every character in the finite band, hence to every linear
combination of those characters. Compare with a uniformly close
polynomial using Pythagoras. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03 Filter Topology
open scoped ComplexConjugate

variable {f g h : ℝ → ℂ} {N M : ℕ} {n : ℤ}

theorem innerDifferenceLeft (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) :
    PeriodicInner (f-g) h = PeriodicInner f h - PeriodicInner g h := by
  have he := innerSumLeft (subPeriodic hf hg) hg hh
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

theorem innerDifferenceRight (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) :
    PeriodicInner f (g-h) = PeriodicInner f g - PeriodicInner f h := by
  have he := innerSumRight hf (subPeriodic hg hh) hh
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

theorem partialSumPeriodic (N : ℕ) (f : ℝ → ℂ) : ContinuousPeriodic (fourierSum N f) :=
  periodicTrigSum ..

theorem extendedFourierConvergence (hf : ContinuousPeriodic f) :
    ConvergesIn MeanSquareDistance 1 (partialFourierMap f) (asPeriodic hf) := by
  have agreement : FourierTransform f = ContinuousFourierTransform ⟨f, hf⟩ :=
    fourierTransformExtension ⟨f, hf⟩
  have sums : partialFourierMap f = continuousPartialFourierMap ⟨f, hf⟩ := by
    funext N
    exact Subtype.ext (Subtype.ext (congrArg (trigSum N) agreement))
  rw [sums]
  exact theorem_5_5_1 ⟨f, hf⟩

theorem extendedFourierResidualLimit (hf : ContinuousPeriodic f) :
    Tendsto (fun N => PeriodicNorm (f - fourierSum N f)) atTop (𝓝 0) := by
  have agreement : FourierTransform f = ContinuousFourierTransform ⟨f, hf⟩ :=
    fourierTransformExtension ⟨f, hf⟩
  have residual := p120_l17 ⟨f, hf⟩
  simp only [← periodicNormExtension] at residual
  simp only [fourierSum, agreement]
  exact residual

end

end Tao.Analysis2.Chapter05
