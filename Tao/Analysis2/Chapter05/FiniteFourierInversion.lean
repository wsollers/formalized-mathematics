import Tao.Analysis2.Chapter05.FiniteFourierCoefficients
import Tao.Analysis2.Chapter05.PolynomialFourierSeries

/-! Definition 5.3.7 and Remark 5.3.8 (PDF 114–115).
Embed the real functions in the displayed definition into the complex
space used in the surrounding formulas. The symmetric partial sums
of a polynomial stabilize exactly, simultaneously at every point. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03 Filter Topology

variable {f : ℝ → ℂ}

/-- Extension of the transform to the discontinuous examples on PDF 115. -/
def FourierTransform (f : ℝ → ℂ) (n : ℤ) := PeriodicInner f (character n)

theorem fourierTransformExtension (f : ContinuousPeriodicFunction) :
    FourierTransform f.val = ContinuousFourierTransform f :=
  funext fun n => periodicInnerExtension f (characterFunction n)

theorem realFourierTransformExtension (f : RealPeriodicFunction) :
    FourierTransform (fun x => (f.val x : ℂ)) = RealFourierTransform f :=
  fourierTransformExtension (complexifyPeriodic f)

theorem extendedCoefficientIntegral (f : ℝ → ℂ) (n : ℤ) :
    FourierTransform f n = complexIntegral 0 1 (fun t => f t * character (-n) t) := by
  simp only [characterNeg]
  rfl

theorem extendedRealCoefficientIntegral (f : ℝ → ℝ) (n : ℤ) :
    FourierTransform (fun t => (f t:ℂ)) n =
      complexIntegral 0 1 (fun t => (f t:ℂ) * character (-n) t) :=
  extendedCoefficientIntegral _ _

def fourierSum (N : ℕ) (f : ℝ → ℂ) := trigSum N (FourierTransform f)

def coefficientEnergy (N : ℕ) (f : ℝ → ℂ) :=
  ∑ n ∈ frequencyBand N, ‖FourierTransform f n‖ ^ 2

theorem extendedFourierSumExact {N M : ℕ} {c : ℤ → ℂ} (large : N ≤ M)
    (expansion : f = trigSum N c) : fourierSum M f = f := by
  subst f
  have agreement : FourierTransform (trigSum N c) = ContinuousFourierTransform (trigSumFunction N c) :=
    fourierTransformExtension (trigSumFunction N c)
  rw [fourierSum, agreement]
  exact (p115_l03 (f := trigSumFunction N c) rfl).1 M large

theorem extendedCoefficientEnergy (M : ℕ) (f : ContinuousPeriodicFunction) :
    coefficientEnergy M f.val = continuousCoefficientEnergy M f := by
  rw [coefficientEnergy, fourierTransformExtension]
  rfl

theorem extendedEnergyExact {N M : ℕ} {c : ℤ → ℂ} (large : N ≤ M)
    (expansion : f = trigSum N c) : coefficientEnergy M f = PeriodicNorm f ^ 2 := by
  subst f
  refine (extendedCoefficientEnergy M (trigSumFunction N c)).trans ?_
  exact (p115_l27 (f := trigSumFunction N c) (c := c) large rfl).trans
    (congrArg (· ^ 2) (periodicNormExtension (trigSumFunction N c))).symm

theorem remark_5_3_8_support (hf : TrigPolynomial f) :
    ∃ N, ∀ n ∉ frequencyBand N, FourierTransform f n = 0 := by
  obtain ⟨_,N,c,rfl⟩ := hf
  refine ⟨N, ?_⟩
  intro n outside
  have beyond : n > N ∨ n < -(N : ℤ) := by
    rw [inFrequencyBand] at outside
    omega
  have zero := (corollary_5_3_6 (f := trigSumFunction N c) N c rfl).2.1 n beyond
  exact (periodicInnerExtension (trigSumFunction N c) (characterFunction n)).trans zero.symm

abbrev FiniteFourierSupport := @remark_5_3_8_support

theorem remark_5_3_8 (hf : TrigPolynomial f) :
    ∃ N, ∀ M ≥ N, fourierSum M f = f ∧ coefficientEnergy M f = PeriodicNorm f ^ 2 := by
  obtain ⟨_,N,c,he⟩ := hf
  exact ⟨N,fun _ h => ⟨extendedFourierSumExact h he,extendedEnergyExact h he⟩⟩

abbrev ExactFourierStabilization := @remark_5_3_8

theorem p115_l15 (hf : TrigPolynomial f) :
    UniformLimitIn dist (fun N => fourierSum N f) f ∧
    PointwiseIn dist (fun N => fourierSum N f) f := by
  obtain ⟨N,hN⟩ := remark_5_3_8 hf
  suffices h : UniformLimitIn dist (fun M => fourierSum M f) f from
    ⟨h,exercise_3_2_2_a (distLaws ℂ) h⟩
  intro ε hε
  refine ⟨N+1,by omega,fun m hm x => ?_⟩
  change dist (fourierSum m f x) (f x) < ε
  rwa [(hN m (by omega)).1,dist_self]

abbrev PolynomialFourierConvergence := @p115_l15

theorem p115_l22 (hf : TrigPolynomial f) (x : ℝ) :
    Tendsto (fun N => ∑ n ∈ frequencyBand N, FourierTransform f n * character n x)
      atTop (𝓝 (f x)) := by
  simp_rw [← trigSumAt]
  exact convergenceBridge.mp ((p115_l15 hf).2 x)

abbrev PolynomialPointwiseFourierSeries := @p115_l22

theorem p115_l28 (hf : TrigPolynomial f) :
    Tendsto (fun M => coefficientEnergy M f) atTop (𝓝 (PeriodicNorm f ^ 2)) := by
  obtain ⟨N,hN⟩ := remark_5_3_8 hf
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun m hm => (hN m hm).2.symm⟩)

abbrev PolynomialPlancherelFormula := @p115_l28

def partialFourierMap (f : ℝ → ℂ) (N : ℕ) : PeriodicMap :=
  asPeriodic (periodicTrigSum N (FourierTransform f))

theorem p115_l40 (hf : TrigPolynomial f) :
    ConvergesIn MeanSquareDistance 1 (partialFourierMap f) (asPeriodic hf.1) :=
  exercise_5_2_6_a _ _ (p115_l15 hf).1

abbrev PolynomialMeanSquareInversion := @p115_l40

end

end Tao.Analysis2.Chapter05
