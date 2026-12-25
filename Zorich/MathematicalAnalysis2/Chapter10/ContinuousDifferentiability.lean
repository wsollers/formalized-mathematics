import Zorich.MathematicalAnalysis2.Chapter10.DerivativeMapping

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f g : X → Y}

-- PDF 92:45–50. Keep the domain of (10.50) explicit. The ambient
-- function supplies values for the increment notation of §10.3.
def formula_10_50 (_domain : IsOpen U) (f : X → Y) : U → Y :=
  fun x => f x

-- PDF 92:50–93:8. The unique function of §10.3 sends each point
-- in U to the continuous linear mapping tangent to f there.
abbrev formula_10_51 (d : differentiableOnOpenSet K U f) : U → continuousLinearSubspace K X Y :=
  p079_l16 d

-- PDF 93:9–11. Use the transformation norm established in §10.2.
abbrev p093_l09 (K X Y : Type*) [RCLike K]
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y] :
    NormedAddCommGroup (continuousLinearSubspace K X Y) :=
  letI : Norm (continuousLinearSubspace K X Y) := ⟨continuousLinearNorm K X Y⟩
  NormedAddCommGroup.ofCore (p075_l06 K X Y)

-- PDF 93:12–14. Continuity is required of the operator-valued function.
def definition_10_4_1 (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (U : Set X) (f : X → Y) : Prop :=
  letI := p093_l09 K X Y
  ∃ d : differentiableOnOpenSet K U f, Continuous (formula_10_51 d)

-- PDF 93:15–19. Members of C¹(U,Y) are functions on U.
def p093_l15 (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (domain : IsOpen U) : Set (U → Y) :=
  {φ | ∃ f : X → Y, formula_10_50 domain f = φ ∧ definition_10_4_1 K U f}

-- The definition does not depend on any values chosen outside U.
-- Both increments in (10.31) have their endpoints in U.
theorem derivativeMappingOnRestriction (d : differentiableOnOpenSet K U f)
    (e : differentiableOnOpenSet K U g) (same : formula_10_50 d.1 f = formula_10_50 e.1 g) :
    formula_10_51 d = formula_10_51 e := by
  have agrees (x : X) (member : x ∈ U) : f x = g x := congrFun same ⟨x, member⟩
  funext x
  apply (proposition_10_3_1 (d.2 x x.property)).unique (derivativeMapping_at d x)
  obtain ⟨inside, α, equation, small⟩ := derivativeMapping_at e x
  refine ⟨inside, α, ?_, small⟩
  intro h admissible
  rw [agrees (x + h) admissible, agrees x x.property]
  exact equation h admissible

-- PDF 93:20–24. For a differentiable mapping this is precisely
-- continuity of its derivative on U in the transformation norm.
theorem p093_l20 (d : differentiableOnOpenSet K U f) :
    letI := p093_l09 K X Y
    formula_10_50 d.1 f ∈ p093_l15 K d.1 ↔ Continuous (formula_10_51 d) := by
  letI := p093_l09 K X Y
  constructor
  · rintro ⟨g, agrees, e, continuous⟩
    rw [← derivativeMappingOnRestriction e d agrees]
    exact continuous
  intro continuous
  exact ⟨f, rfl, d, continuous⟩

abbrev MappingOnOpenDomain := @formula_10_50
abbrev TangentOperatorMapping := @formula_10_51
abbrev LinearTransformationNormedGroup := @p093_l09
abbrev ContinuouslyDifferentiableOnOpenSet := @definition_10_4_1
abbrev ContinuouslyDifferentiableMappings := @p093_l15
abbrev ContinuouslyDifferentiableIffDerivativeContinuous := @p093_l20

end
end Zorich.MathematicalAnalysis2.Chapter10
