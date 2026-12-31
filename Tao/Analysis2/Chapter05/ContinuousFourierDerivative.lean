import Tao.Analysis2.Chapter05.ComplexParts
import Tao.Analysis2.Chapter05.FourierCoefficients

/-! Exercise 5.5.4, PDF 123–124. Differentiate the translation
identity, then integrate by parts against the negative frequency
character. The equal endpoint products cancel. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter03 Complex

variable {f g : ℝ → ℂ}

theorem derivativePeriodic (periodic : ContinuousPeriodic f)
    (derivative : ∀ x, HasDerivAt f (g x) x) (continuous : Continuous g) :
    ContinuousPeriodic g := by
  refine ⟨⟨zero_lt_one, fun x => ?_⟩, continuous⟩
  have translate := (derivative (x+1)).scomp x ((hasDerivAt_id' x).add_const 1)
  rw [one_smul, show (f ∘ fun t => t + 1) = f from funext periodic.1.2] at translate
  exact translate.unique (derivative x)

/-- Restrict a complex-valued derivative to the two real components
on the closed unit interval, including the endpoint derivatives. -/
theorem unitComplexPrimitive (derivative : ∀ x, HasDerivAt f (g x) x) :
    ComplexIntervalPrimitive 0 1 g f := by
  constructor
  · intro x inside
    exact ⟨segmentAccumulation zero_lt_one inside,
      (reCLM.hasFDerivAt.comp_hasDerivAt x (derivative x)).hasDerivWithinAt⟩
  · intro x inside
    exact ⟨segmentAccumulation zero_lt_one inside,
      (imCLM.hasFDerivAt.comp_hasDerivAt x (derivative x)).hasDerivWithinAt⟩

theorem exercise_5_5_4 (periodic : ContinuousPeriodic f)
    (derivative : ∀ x, HasDerivAt f (g x) x) (continuous : Continuous g) :
    ∃ periodicDerivative : ContinuousPeriodic g, ∀ n : ℤ,
      ContinuousFourierTransform ⟨g, periodicDerivative⟩ n =
        angularFactor n * ContinuousFourierTransform ⟨f, periodic⟩ n := by
  have periodicDerivative := derivativePeriodic periodic derivative continuous
  refine ⟨periodicDerivative, fun n => ?_⟩
  let multiplier := angularFactor (-n : ℤ)
  let slope := fun x => character (-n) x * multiplier
  have characterRule : ∀ x, HasDerivAt (character (-n)) (slope x) x :=
    fun x => harmonicDerivative ((-n : ℤ) : ℝ) x
  have continuousSlope : Continuous slope := (p113_l29 (-n)).2.mul continuous_const
  obtain ⟨z, firstArea, secondArea⟩ := p110_l36_parts zero_le_one
    (continuousComplexArea zero_le_one continuous)
    (continuousComplexArea zero_le_one continuousSlope)
    (unitComplexPrimitive derivative) (unitComplexPrimitive characterRule)
  have firstValue : z = ContinuousFourierTransform ⟨g, periodicDerivative⟩ n :=
    firstArea.unique (fourierCharacterArea ⟨g, periodicDerivative⟩ n)
  have same : f * slope = fun x => multiplier * (f x * character (-n) x) := by
    funext x
    rw [Pi.mul_apply]
    unfold slope
    ring
  have endpoints : f 1 = f 0 := by simpa using periodic.1.2 0
  have characters : character (-n) 1 = character (-n) 0 := by simpa using (p113_l29 (-n)).1.2 0
  rw [same, endpoints, characters, sub_self, zero_sub, firstValue] at secondArea
  have formula := secondArea.unique ((fourierCharacterArea ⟨f, periodic⟩ n).scale multiplier)
  have sign : multiplier = -angularFactor n := by
    unfold multiplier angularFactor
    push_cast
    ring
  rw [sign, neg_mul] at formula
  exact neg_inj.mp formula

abbrev FourierTransformDerivative := @exercise_5_5_4

end

end Tao.Analysis2.Chapter05
