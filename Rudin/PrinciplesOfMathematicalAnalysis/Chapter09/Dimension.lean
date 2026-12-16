import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Submodule
variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]

theorem theorem_9_2 {v : ι → X} (h : span ℝ (range v) = ⊤) :
    finrank ℝ X ≤ Fintype.card ι := finrank_le_of_span_eq_top h
noncomputable abbrev SpanningBound := @theorem_9_2

theorem corollary_9_2 (n : ℕ) : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  rw [finrank_euclideanSpace, Fintype.card_fin]
noncomputable abbrev EuclideanDimension := @corollary_9_2

theorem theorem_9_3 [FiniteDimensional ℝ X] (v : ι → X) (h : Fintype.card ι = finrank ℝ X) :
    span ℝ (range v) = ⊤ ↔ LinearIndependent ℝ v :=
  ⟨fun e => linearIndependent_of_top_le_span_of_card_eq_finrank e.ge h,
    fun l => l.span_eq_top_of_card_eq_finrank' h⟩
noncomputable abbrev IndependenceAndSpan := @theorem_9_3

theorem theorem_9_3_basis (X : Type*) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] :
    Nonempty (Basis (Fin (finrank ℝ X)) ℝ X) ∧
      ∀ (ι : Type*) [Fintype ι], Basis ι ℝ X → Fintype.card ι = finrank ℝ X :=
  ⟨⟨Module.finBasis ℝ X⟩, fun _ _ b => (finrank_eq_card_basis b).symm⟩
noncomputable abbrev BasisCardinality := @theorem_9_3_basis

theorem theorem_9_3_extend {s : Set X} (hs : LinearIndepOn ℝ id s) :
    ∃ t : Set X, s ⊆ t ∧ ∃ b : Basis t ℝ X, range b = t :=
  ⟨_, hs.subset_extend (subset_univ s), Basis.extend hs, Basis.range_extend hs⟩
noncomputable abbrev ExtendIndependent := @theorem_9_3_extend

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
