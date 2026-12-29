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

end

end Tao.Analysis2.Chapter05
