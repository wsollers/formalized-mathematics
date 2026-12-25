import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DerivativeMapping
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 81:25–29. The derivative is operator-valued, as on PDF 79.
-- The continuity hypothesis from Example 2 is necessary on normed spaces.
theorem p081_l25 (f : X →ₗ[K] Y) :
    Continuous f ↔ ∃ d : differentiableOnOpenSet K Set.univ f,
      ∀ x, (p079_l16 d x).val = f := by
  constructor
  · intro continuous
    let L : continuousLinearSubspace K X Y := ⟨f, continuous⟩
    have differentiable : differentiableOnOpenSet K Set.univ f := by
      refine ⟨isOpen_univ, ?_⟩
      intro x _
      obtain ⟨atPoint, _⟩ := example_10_3_2 L x
      exact atPoint
    refine ⟨differentiable, fun x => ?_⟩
    obtain ⟨atPoint, linearPart⟩ := example_10_3_2 L x
    have same := (proposition_10_3_1 atPoint).unique
      (derivativeMapping_at differentiable x) (differentialAt_spec atPoint)
    rw [same, linearPart]
  rintro ⟨differentiable, _⟩
  exact continuous_iff_continuousAt.mpr fun x =>
    p079_l24 (differentiable.2 x (Set.mem_univ x))

abbrev ConstantDerivativeOfLinearMapping := @p081_l25

end Zorich.MathematicalAnalysis2.Chapter10
