import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Submodule
variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]

theorem definition_9_1 (s : Set X) :
    (s.Nonempty ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ (∀ c : ℝ, ∀ x ∈ s, c • x ∈ s)) ↔
    ∃ V : Submodule ℝ X, (V : Set X) = s := by
  constructor
  · rintro ⟨⟨x, hx⟩, a, m⟩
    exact ⟨{ carrier := s
             zero_mem' := by simpa using m 0 x hx
             add_mem' := fun hx hy => a _ hx _ hy
             smul_mem' := fun c y hy => m c y hy }, rfl⟩
  · rintro ⟨V, rfl⟩
    exact ⟨⟨0, V.zero_mem⟩, fun _ hx _ hy => V.add_mem hx hy, fun c _ hx => V.smul_mem c hx⟩
noncomputable abbrev VectorSubspace := @definition_9_1

def definition_9_1_combination (v : ι → X) (c : ι → ℝ) := ∑ i, c i • v i
noncomputable abbrev LinearCombination := @definition_9_1_combination

theorem definition_9_1_span (s : Set X) (x : X) :
    x ∈ span ℝ s ↔ ∃ (c : X → ℝ) (t : Finset X), ↑t ⊆ s ∧ ∑ y ∈ t, c y • y = x := by
  constructor
  · intro hx
    obtain ⟨c, t, h, _, e⟩ := mem_span_iff_exists_finset_subset.mp hx
    exact ⟨c, t, h, e⟩
  · rintro ⟨c, t, h, rfl⟩
    exact Submodule.sum_mem _ fun y hy => smul_mem _ _ (subset_span (h hy))
noncomputable abbrev SpanOfSet := @definition_9_1_span

theorem definition_9_1_space (s : Set X) :
    (span ℝ s : Set X).Nonempty ∧
    (∀ x ∈ span ℝ s, ∀ y ∈ span ℝ s, x + y ∈ span ℝ s) ∧
    (∀ c : ℝ, ∀ x ∈ span ℝ s, c • x ∈ span ℝ s) :=
  (definition_9_1 _).mpr ⟨_, rfl⟩
noncomputable abbrev SpanIsSpace := @definition_9_1_space

theorem definition_9_1_independent (v : ι → X) :
    LinearIndependent ℝ v ↔ ∀ c : ι → ℝ, LinearCombination v c = 0 → ∀ i, c i = 0 :=
  Fintype.linearIndependent_iff
noncomputable abbrev IndependentVectors := @definition_9_1_independent

theorem definition_9_1_nonzero {v : ι → X} (h : LinearIndependent ℝ v) (i : ι) : v i ≠ 0 :=
  h.ne_zero i
noncomputable abbrev IndependentNonzero := @definition_9_1_nonzero

theorem definition_9_1_dimension (X : Type*) [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (r : ℕ) :
    finrank ℝ X = r ↔ (∃ v : Fin r → X, LinearIndependent ℝ v) ∧
      ¬ ∃ v : Fin (r + 1) → X, LinearIndependent ℝ v := by
  have e (k : ℕ) : (∃ v : Fin k → X, LinearIndependent ℝ v) ↔ k ≤ finrank ℝ X := by
    constructor
    · rintro ⟨v, h⟩
      simpa using h.fintype_card_le_finrank
    exact exists_linearIndependent_of_le_finrank
  rw [e, e]
  omega
noncomputable abbrev DimensionCriterion := @definition_9_1_dimension

theorem definition_9_1_zero (X : Type*) [AddCommGroup X] [Module ℝ X] :
    finrank ℝ (⊥ : Submodule ℝ X) = 0 := by simp
noncomputable abbrev ZeroSpaceDimension := @definition_9_1_zero

theorem definition_9_1_basis (v : ι → X) :
    (∃ b : Basis ι ℝ X, ⇑b = v) ↔ LinearIndependent ℝ v ∧ span ℝ (range v) = ⊤ := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.linearIndependent, b.span_eq⟩
  · rintro ⟨h, e⟩
    exact ⟨Basis.mk h e.ge, funext (Basis.mk_apply _ _)⟩
noncomputable abbrev BasisCriterion := @definition_9_1_basis

theorem definition_9_1_coordinates (b : Basis ι ℝ X) (x : X) :
    ∃! c : ι → ℝ, LinearCombination b c = x := by
  simp only [LinearCombination, definition_9_1_combination, ← b.equivFun_symm_apply]
  exact b.equivFun.symm.bijective.existsUnique x
noncomputable abbrev UniqueCoordinates := @definition_9_1_coordinates

theorem definition_9_1_standard (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, x i • EuclideanSpace.single i (1 : ℝ) = x := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
noncomputable abbrev StandardExpansion := @definition_9_1_standard

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
