import Zorich.MathematicalAnalysis2.Chapter10.HigherDifferentials
import Zorich.MathematicalAnalysis2.Chapter10.PartialDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget
open scoped ENNReal

universe u
variable (K : Type*) [RCLike K] {m : ℕ} (X : Fin m → Type u) (Y : Type u)
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞}

-- PDF 102:31–39. In ∂ᵢ₁...ᵢₙ each new outer argument belongs to
-- the factor named by its own index. Factors need not be equal.
def partialRange : List (Fin m) → DifferentialRange K :=
  List.rec ⟨Y⟩ fun i _ previous => ⟨continuousLinearSubspace K (X i) previous.carrier⟩

variable {X Y} (U : Set (PiLp p X)) (f : PiLp p X → Y)

-- Start with f and differentiate from the rightmost index to
-- the leftmost. At each step use the domain of the preceding
-- derivative and vary just one coordinate as in Definition 4.
def p102_l31 : (indices : List (Fin m)) →
    DifferentialMapping (PiLp p X) (partialRange K X Y indices).carrier :=
  List.rec (motive := fun indices =>
      DifferentialMapping (PiLp p X) (partialRange K X Y indices).carrier)
    ⟨U, f⟩ fun i _ previous =>
      ⟨{x | definition_10_3_1 (partialDomain previous.domain x i)
        (definition_10_3_3 previous.representative x i) (x i) K},
       fun x => tangentRepresentative K (partialDomain previous.domain x i)
        (definition_10_3_3 previous.representative x i) (x i)⟩

-- The slice passes through x. Hence a partial derivative can only
-- be defined where the original mapping was defined.
theorem higherPartialDomainSubset (indices : List (Fin m)) :
    (p102_l31 K U f indices).domain ⊆ U := by
  induction indices with
  | nil => exact Set.Subset.rfl
  | cons i indices previous =>
    intro x member
    apply previous
    have atBase : x i ∈ partialDomain (p102_l31 K U f indices).domain x i :=
      interior_subset member.1
    change coordinateSlice x i (x i) ∈ (p102_l31 K U f indices).domain at atBase
    rwa [coordinateSliceAtBase] at atBase

-- Each step gives exactly the unique tangent to the indicated
-- partial mapping, including the first step when indices is empty.
theorem higherPartialAt (indices : List (Fin m)) (i : Fin m) {x : PiLp p X}
    (member : x ∈ (p102_l31 K U f (i :: indices)).domain) :
    let previous := p102_l31 K U f indices
    let value := (p102_l31 K U f (i :: indices)).representative x
    ∀ L : continuousLinearSubspace K (X i) (partialRange K X Y indices).carrier,
      definition_10_3_2 (partialDomain previous.domain x i)
        (definition_10_3_3 previous.representative x i) (x i) L ↔ L = value := by
  let previous := p102_l31 K U f indices
  have existsDerivative : definition_10_3_1 (partialDomain previous.domain x i)
      (definition_10_3_3 previous.representative x i) (x i) K := member
  have tangent := tangentRepresentativeAt existsDerivative
  intro _ _ L
  exact ⟨fun other => (proposition_10_3_1 existsDerivative).unique other tangent,
    fun same => same.symm ▸ tangent⟩

theorem firstProductPartial (i : Fin m) {x : PiLp p X}
    (d : definition_10_3_1 (partialDomain U x i) (definition_10_3_3 f x i) (x i) K) :
    (p102_l31 K U f [i]).representative x = definition_10_3_4 d :=
  ((higherPartialAt K U f [] i (x := x) d _).mp (differentialAt_spec d)).symm

abbrev IteratedPartialDerivative := @p102_l31

end
end Zorich.MathematicalAnalysis2.Chapter10
