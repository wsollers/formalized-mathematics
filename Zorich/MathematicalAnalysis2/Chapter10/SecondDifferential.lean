import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability
import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y}

-- PDF 97:3–13. The initial mapping and its derivative have the
-- common open domain U, as in (10.50) and (10.51).
abbrev formula_10_58 (domain : IsOpen U) (f : X → Y) := formula_10_50 domain f
abbrev formula_10_59 (d : differentiableOnOpenSet K U f) := formula_10_51 d

-- PDF 97:14–16. Equip Y₁ = L(X;Y) with the transformation norm
-- of §10.2. Use these instances only when differentiating into Y₁.
namespace DifferentialTarget

scoped instance operatorGroup : NormedAddCommGroup (continuousLinearSubspace K X Y) :=
  p093_l09 K X Y

scoped instance operatorSpace : NormedSpace K (continuousLinearSubspace K X Y) :=
  NormedSpace.ofCore (p075_l06 K X Y)

end DifferentialTarget

open DifferentialTarget

-- For the increment formula keep a representative on X. Its value
-- at a point of differentiability is always the tangent map there.
def tangentRepresentative (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (U : Set X) (f : X → Y) (x : X) : continuousLinearSubspace K X Y := by
  classical
  exact if d : definition_10_3_1 U f x K then differentialAt d else 0

theorem tangentRepresentativeAt {x : X} (d : definition_10_3_1 U f x K) :
    definition_10_3_2 U f x (tangentRepresentative K U f x) := by
  simpa only [tangentRepresentative, dif_pos d] using differentialAt_spec d

theorem tangentRepresentativeOn (d : differentiableOnOpenSet K U f) :
    U.restrict (tangentRepresentative K U f) = formula_10_59 d := by
  funext x
  exact (proposition_10_3_1 (d.2 x x.property)).unique
    (tangentRepresentativeAt (d.2 x x.property)) (derivativeMapping_at d x)

-- PDF 97:17–20. Differentiate the operator-valued function once
-- more. Its values now send vectors in X to operators from X to Y.
def secondDifferential (_d : differentiableOnOpenSet K U f)
    (twice : differentiableOnOpenSet K U (tangentRepresentative K U f)) :
    U → continuousLinearSubspace K X (continuousLinearSubspace K X Y) :=
  formula_10_59 twice

-- This derivative works for every representative of (10.59).
-- Both endpoints of an admissible increment are in U, so the
-- expansion and its remainder are unchanged by the choice.
theorem p097_l17 (d : differentiableOnOpenSet K U f)
    (twice : differentiableOnOpenSet K U (tangentRepresentative K U f)) :
    ∃! B : U → continuousLinearSubspace K X (continuousLinearSubspace K X Y),
      ∀ F : X → continuousLinearSubspace K X Y, U.restrict F = formula_10_59 d →
        ∀ x : U, definition_10_3_2 U F x (B x) := by
  refine ⟨secondDifferential d twice, ?_, ?_⟩
  · intro F represents x
    have same : U.restrict F = U.restrict (tangentRepresentative K U f) :=
      represents.trans (tangentRepresentativeOn d).symm
    have value (z : X) (member : z ∈ U) : F z = tangentRepresentative K U f z :=
      congrFun same ⟨z, member⟩
    obtain ⟨inside, α, expansion, small⟩ := derivativeMapping_at twice x
    refine ⟨inside, α, ?_, small⟩
    intro h member
    rw [value _ member, value x x.property]
    exact expansion h member
  intro B property
  funext x
  exact (proposition_10_3_1 (twice.2 x x.property)).unique
    (property _ (tangentRepresentativeOn d) x) (derivativeMapping_at twice x)

abbrev InitialMappingForHigherDerivatives := @formula_10_58
abbrev FirstDerivativeForIteration := @formula_10_59
abbrev UniqueSecondDifferential := @p097_l17

end
end Zorich.MathematicalAnalysis2.Chapter10
