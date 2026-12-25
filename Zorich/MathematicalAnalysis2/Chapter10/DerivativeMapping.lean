import Zorich.MathematicalAnalysis2.Chapter10.UniqueDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {E : Set X} {f : X → Y}

-- PDF 79:13–15. Differentiability on the open set means
-- differentiability at each of its points in Definition 1.
def differentiableOnOpenSet (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (E : Set X) (f : X → Y) : Prop :=
  IsOpen E ∧ ∀ x ∈ E, definition_10_3_1 E f x K

-- Proposition 1 determines one operator at each point. The pointwise
-- uniqueness then determines the whole function on E.
theorem p079_l13 (differentiable : differentiableOnOpenSet K E f) :
    ∃! g : E → continuousLinearSubspace K X Y, ∀ x : E, definition_10_3_2 E f x (g x) := by
  have uniqueAt (x : E) := proposition_10_3_1 (differentiable.2 x x.property)
  choose g value using fun x : E => (uniqueAt x).exists
  refine ⟨g, value, ?_⟩
  intro other agrees
  funext x
  exact (uniqueAt x).unique (agrees x) (value x)

-- PDF 79:16–23. The derivative f′ has domain E. Continuity here
-- refers to each linear transformation f′(x) on X.
def p079_l16 (differentiable : differentiableOnOpenSet K E f) :
    E → continuousLinearSubspace K X Y :=
  Classical.choose (p079_l13 differentiable).exists

theorem derivativeMapping_at (differentiable : differentiableOnOpenSet K E f) (x : E) :
    definition_10_3_2 E f x (p079_l16 differentiable x) :=
  Classical.choose_spec (p079_l13 differentiable).exists x

abbrev UniqueDerivativeMapping := @p079_l13
abbrev DerivativeMapping := @p079_l16

end
end Zorich.MathematicalAnalysis2.Chapter10
