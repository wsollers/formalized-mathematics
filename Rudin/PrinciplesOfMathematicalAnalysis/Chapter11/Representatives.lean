import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Complete

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
open scoped InnerProductSpace
local notation "Q" => definition_11_34
local notation "N" => definition_11_34_norm

theorem theorem_11_42_exception :
    letI : MeasurableSpace Bool := ⊥
    ∃ f g : Bool → ℂ, Q (0 : Measure Bool) f ∧ f =ᵐ[(0 : Measure Bool)] g ∧
      ¬ Q (0 : Measure Bool) g := by
  letI : MeasurableSpace Bool := ⊥
  let g : Bool → ℂ := fun b => if b then 1 else 0
  refine ⟨0,g,⟨measurable_const,by simp⟩,by simp [Filter.EventuallyEq],fun h => ?_⟩
  have t := MeasurableSpace.measurableSet_bot_iff.mp (h.1 (measurableSet_singleton (1:ℂ)))
  rcases t with t|t
  · have a : true ∈ g ⁻¹' {1} := by simp [g]
    rw [t] at a
    exact a
  · have a : false ∈ g ⁻¹' {1} := t.symm ▸ mem_univ _
    simp [g] at a
noncomputable abbrev NullModificationCounterexample := @theorem_11_42_exception

theorem theorem_11_42_representative (i : Q μ f) (m : Measurable g) (e : f =ᵐ[μ] g) :
    Q μ g ∧ N μ (f-g) = 0 := by
  have h := (definition_11_34_bridge.mp i).2
  have j := h.ae_eq e
  exact ⟨definition_11_34_bridge.mpr ⟨m,j⟩,(remark_11_37 h j).2.mpr e⟩
noncomputable abbrev MeasurableNullModification := @theorem_11_42_representative

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
