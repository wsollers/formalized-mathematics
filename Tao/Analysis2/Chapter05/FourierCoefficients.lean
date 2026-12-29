import Tao.Analysis2.Chapter05.CharacterCoefficients

/-! Definition 5.3.7, PDF 114. The printed input space consists
of real-valued continuous functions of period one. View such a
function as complex-valued before taking the inner product. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

abbrev RealPeriodicFunction := {f : ℝ → ℝ // Continuous f ∧ ∀ x, f (x + 1) = f x}

/-- Inclusion of the real periodic functions in the complex space of §5.2. -/
def complexifyPeriodic (f : RealPeriodicFunction) : ContinuousPeriodicFunction :=
  ⟨fun x => (f.val x : ℂ), ⟨zero_lt_one, fun x => congrArg Complex.ofReal (f.property.2 x)⟩,
    Complex.continuous_ofReal.comp f.property.1⟩

/-- The same pairing on the complex space used by Corollary 5.3.6. -/
def ContinuousFourierTransform (f : ContinuousPeriodicFunction) (n : ℤ) : ℂ :=
  ContinuousPeriodicInner f (characterFunction n)

def definition_5_3_7 (f : RealPeriodicFunction) : ℤ → ℂ :=
  ContinuousFourierTransform (complexifyPeriodic f)

abbrev RealFourierTransform := definition_5_3_7

/-- On a trigonometric polynomial this reformulates the coefficient
calculation preceding Definition 5.3.7. -/
theorem transformOfTrigSum (N : ℕ) (c : ℤ → ℂ) :
    ContinuousFourierTransform (trigSumFunction N c) = truncated N c :=
  funext (corollary_5_3_6_coeff N c)

/-- In the second slot of the inner product the character is
conjugated. Remark 5.2.4 supplies both component areas. -/
theorem fourierCharacterArea (f : ContinuousPeriodicFunction) (n : ℤ) :
    ComplexArea 0 1 (fun x => f.val x * character (-n) x)
      (ContinuousFourierTransform f n) := by
  simp only [characterNeg]
  exact remark_5_2_4 f.property (p113_l29 n)

/-- PDF 114, lines 45–49. Write the negative frequency with the
exponent −2πinx in the printed order. -/
theorem p114_l45 (f : ContinuousPeriodicFunction) (n : ℤ) :
    ContinuousFourierTransform f n = complexDarbouxIntegral 0 1
      (fun x => f.val x * Chapter04.complexExp
        (-2 * (Chapter04.firstSineZero : ℂ) * Complex.I * n * x)) := by
  have negativeFrequency (x : ℝ) : character (-n) x = Chapter04.complexExp
      (-2 * (Chapter04.firstSineZero : ℂ) * Complex.I * n * x) := by
    rw [characterExponential, Int.cast_neg]
    congr 1
    ring
  simp_rw [← negativeFrequency]
  exact (fourierCharacterArea f n).value.symm

abbrev FourierCoefficientIntegral := p114_l45

/-- PDF 114, lines 42–44. On the printed real domain, embed the
input in the complex space before pairing with the character. -/
theorem p114_l42 (f : RealPeriodicFunction) (n : ℤ) :
    RealFourierTransform f n =
      ContinuousPeriodicInner (complexifyPeriodic f) (characterFunction n) ∧
    RealFourierTransform f n = complexDarbouxIntegral 0 1
      (fun x => (f.val x : ℂ) * Chapter04.complexExp
        (-2 * (Chapter04.firstSineZero : ℂ) * Complex.I * n * x)) :=
  ⟨rfl, p114_l45 (complexifyPeriodic f) n⟩

abbrev RealInputFourierCoefficient := p114_l42

end

end Tao.Analysis2.Chapter05
