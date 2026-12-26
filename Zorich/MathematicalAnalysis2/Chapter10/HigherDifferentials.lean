import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

universe u

-- Each step changes the range space. Keep its norm and its scalar
-- action with the carrier so that the next tangent map uses both.
structure DifferentialRange (K : Type*) [RCLike K] where
  carrier : Type u
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace K carrier]

attribute [scoped instance] DifferentialRange.group DifferentialRange.space

variable (K : Type*) [RCLike K] (X Y : Type u)
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

def derivativeRange : ℕ → DifferentialRange K :=
  Nat.rec ⟨Y⟩ fun _ previous => ⟨continuousLinearSubspace K X previous.carrier⟩

structure DifferentialMapping (X Y : Type*) where
  domain : Set X
  representative : X → Y

variable {X Y} (U : Set X) (f : X → Y)

-- PDF 97:21–23. At order zero start with (10.58). At every
-- subsequent order take the tangent map where it exists.
def definition_10_5_1 : (n : ℕ) → DifferentialMapping X (derivativeRange K X Y n).carrier :=
  Nat.rec (motive := fun n => DifferentialMapping X (derivativeRange K X Y n).carrier)
    ⟨U, f⟩ fun _ previous =>
      ⟨{x | definition_10_3_1 previous.domain previous.representative x K},
        tangentRepresentative K previous.domain previous.representative⟩

-- At each step the preceding derivative is defined on a whole
-- neighborhood. Values assigned outside its domain play no role.
theorem derivativeDomainInterior (n : ℕ) :
    (definition_10_5_1 K U f (n + 1)).domain ⊆
      interior (definition_10_5_1 K U f n).domain :=
  fun _ member => member.1

theorem derivativeDomainSubset (n : ℕ) : (definition_10_5_1 K U f n).domain ⊆ U := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n previous =>
    exact (derivativeDomainInterior K U f n).trans (interior_subset.trans previous)

-- PDF 97:24–28, (10.60). The value at order n + 1 is the
-- unique transformation tangent to the derivative of order n.
theorem formula_10_60 (n : ℕ) {x : X} (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) :
    let previous := definition_10_5_1 K U f n
    let value := (definition_10_5_1 K U f (n + 1)).representative x
    definition_10_3_2 previous.domain previous.representative x value ∧
      ∀ L, definition_10_3_2 previous.domain previous.representative x L → L = value := by
  let previous := definition_10_5_1 K U f n
  have existsDerivative : definition_10_3_1 previous.domain previous.representative x K := member
  have tangent := tangentRepresentativeAt existsDerivative
  exact ⟨tangent, fun _ other => (proposition_10_3_1 existsDerivative).unique other tangent⟩

abbrev IteratedDifferential := @definition_10_5_1
abbrev RecursiveDifferentialIdentity := @formula_10_60

end
end Zorich.MathematicalAnalysis2.Chapter10
