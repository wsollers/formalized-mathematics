import Tao.Analysis2.Chapter05.PeriodicInnerProduct

/-! PDF 111. The first exponential has constant modulus one.
For the sine wave the double-angle identity reduces the square
integral to a constant and a nonzero harmonic. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter04 Tao.Analysis1.Chapter11

variable {f : ℝ → ℂ}

/-- The extended norm used for the discontinuous square wave. -/
def PeriodicNorm (f : ℝ → ℂ) := Real.sqrt (PeriodicInner f f).re

theorem periodicNormExtension (f : ContinuousPeriodicFunction) :
    PeriodicNorm f.val = ContinuousPeriodicNorm f := by
  rw [PeriodicNorm, periodicInnerExtension f f]
  rfl

theorem extendedNormFormula (periodic : ContinuousPeriodic f) :
    PeriodicNorm f = Real.sqrt (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ∧
    PeriodicNorm f ^ 2 = squareIntegral f ∧
    PeriodicInner f f = ((PeriodicNorm f ^ 2 : ℝ) : ℂ) := by
  rw [periodicNormExtension ⟨f, periodic⟩, periodicInnerExtension ⟨f, periodic⟩ ⟨f, periodic⟩]
  exact p111_l33 periodic

/-- Nonnegativity also holds for the extension to arbitrary functions. -/
theorem extendedNormNonneg (f : ℝ → ℂ) : 0 ≤ PeriodicNorm f := Real.sqrt_nonneg _

theorem harmonicNorm (n : ℤ) : PeriodicNorm (harmonic n) = 1 := by
  have he (x : ℝ) : ‖harmonic n x‖^2 = 1 := by
    rw [harmonic,imaginaryExp,normImaginaryExp,one_pow]
  rw [(extendedNormFormula (p109_l17 n).2.2).1]
  simp only [he,intervalIntegral.integral_const,sub_zero,one_smul,Real.sqrt_one]

theorem example_5_2_6 : PeriodicNorm (harmonic 1) = 1 := by
  simpa using harmonicNorm 1

abbrev FirstHarmonicUnitNorm := example_5_2_6

def p111_l65 (f : ℝ → ℂ) := sSup (range fun t => ‖f t‖)

abbrev PeriodicSup := p111_l65

theorem periodicSupBound (hf : ContinuousPeriodic f) (x : ℝ) : ‖f x‖ ≤ PeriodicSup f := by
  obtain ⟨M,_,h⟩ := lemma_5_1_5_a hf
  exact le_csSup ⟨M,by rintro _ ⟨t,rfl⟩; exact h t⟩ ⟨x,rfl⟩

theorem periodicSupLe {B : ℝ} (h : ∀ x, ‖f x‖ ≤ B) : PeriodicSup f ≤ B :=
  csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact h t)

theorem p111_l66_sup : PeriodicSup (sineWave 1) = 1 := by
  apply le_antisymm
  · apply periodicSupLe
    intro t
    rw [sineWave,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr (theorem_4_7_2_a _).2.1
  · have h := periodicSupBound (p109_l17 1).1 (1/4)
    have he : angle 1 (1/4) = firstSineZero / 2 := by unfold angle; ring
    simpa only [Int.cast_one,sineWave,he,exercise_4_7_3_hint.1,Complex.ofReal_one,norm_one] using h

abbrev SineWaveSupremum := p111_l66_sup

theorem squaredSineWave (x : ℝ) : ‖sineWave 1 x‖^2 = 1/2 - (1/2)*(harmonic 2 x).re := by
  rw [sineWave,Complex.norm_real,Real.norm_eq_abs,sq_abs,harmonic,imaginaryExp,
    ← (theorem_4_7_2_f_parts _).1,
    show angle 2 x = angle 1 x + angle 1 x by unfold angle; ring,
    (theorem_4_7_2_d _ _).1]
  nlinarith [(theorem_4_7_2_a (angle 1 x)).1]

theorem sineSquareIntegral : squareIntegral (sineWave 1) = 1/2 := by
  have hc : ContinuousPeriodic (sineWave 1) := by simpa using (p109_l17 1).1
  have hh : ContinuousPeriodic (harmonic 2) := by simpa using (p109_l17 2).2.2
  have he : complexIntegral 0 1 (harmonic 2) = 0 := by
    simpa using (harmonicIntegral (n := 2) (by decide))
  rw [complexIntegralBridge zero_le_one hh.2] at he
  have hr := continuousComplexIntegral zero_le_one hh.2
  rw [he] at hr
  have hs := (RIcc (show (0:ℝ) ≤ 1 by norm_num) (1/2)).sub (hr.1.scale (1/2))
  have h : RI (Icc (0:ℝ) 1) (fun x => ‖sineWave 1 x‖^2) (1/2) := by
    norm_num only [Complex.zero_re,mul_zero,sub_zero,mul_one] at hs
    exact hs.congr (fun x _ => (squaredSineWave x).symm)
  exact (continuousRealIntegral zero_le_one (hc.2.norm.pow 2)).unique h

theorem p111_l66 : PeriodicNorm (sineWave 1) = 1 / Real.sqrt 2 := by
  have hc : ContinuousPeriodic (sineWave 1) := by simpa using (p109_l17 1).1
  rw [PeriodicNorm,innerSelfIntegral hc.2,Complex.ofReal_re,sineSquareIntegral,
    Real.sqrt_div zero_le_one,Real.sqrt_one]

abbrev SineWaveRootMeanSquare := p111_l66

end

end Tao.Analysis2.Chapter05
