import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace OSearcoid.MetricSpaces.AppendixB
open Module Set Submodule

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem definition_b_22_1_combination (S : Set V) (v : V) :
    v ∈ span K S ↔ ∃ T : Finset V, ↑T ⊆ S ∧ ∃ weights : V → K, ∑ x ∈ T, weights x • x = v := by
  constructor
  · intro member
    obtain ⟨weights, T, inside, _, value⟩ := mem_span_iff_exists_finset_subset.mp member
    exact ⟨T, inside, weights, value⟩
  · rintro ⟨T, inside, weights, rfl⟩
    exact sum_mem fun x member => smul_mem _ _ (subset_span (inside member))
abbrev LinearCombinationsUseOnlyFinitelyManyVectors := @definition_b_22_1_combination

theorem definition_b_22_1_spanning (S : Set V) :
    span K S = ⊤ ↔ ∀ v : V, v ∈ span K S :=
  ⟨fun spans v => by rw [spans]; trivial, fun all => top_unique fun v _ => all v⟩
abbrev SpanningAllVectors := @definition_b_22_1_spanning

theorem definition_b_22_1_basis (S : Set V) :
    (span K S = ⊤ ∧ ∀ T : Set V, T ⊂ S → span K T ≠ ⊤) ↔
      span K S = ⊤ ∧ LinearIndepOn K id S := by
  rw [linearIndepOn_iff_notMem_span]
  simp only [id_eq, Set.image_id']
  constructor
  · rintro ⟨spans, minimal⟩
    refine ⟨spans, fun x member redundant => ?_⟩
    have proper : S \ {x} ⊂ S :=
      ⟨sdiff_subset, fun reverse => (reverse member).2 (mem_singleton _)⟩
    apply minimal _ proper
    apply top_unique
    rw [← spans]
    apply span_le.mpr
    intro y inside
    by_cases equal : y = x
    · exact equal.symm ▸ redundant
    · exact subset_span ⟨inside, equal⟩
  · rintro ⟨spans, independent⟩
    refine ⟨spans, fun T proper smaller => ?_⟩
    obtain ⟨x, member, absent⟩ := (ssubset_iff_of_subset proper.1).mp proper
    have inside : T ⊆ S \ {x} := fun y belongs =>
      ⟨proper.1 belongs, fun equal => absent ((mem_singleton_iff.mp equal) ▸ belongs)⟩
    exact independent x member (span_mono inside (show x ∈ span K T by rw [smaller]; trivial))
abbrev MinimalSpanningSetsAreExactlyIndependentSpanningSets := @definition_b_22_1_basis

theorem definition_b_22_1_finite (V : Type*) [AddCommGroup V] [Module K V] :
    FiniteDimensional K V ↔ ∃ S : Set V, S.Finite ∧ span K S = ⊤ ∧
      ∀ T : Set V, T ⊂ S → span K T ≠ ⊤ := by
  constructor
  · intro finite
    let S := Basis.ofVectorSpaceIndex K V
    have small : _root_.Finite S := Module.Finite.finite_basis (Basis.ofVectorSpace K V)
    refine ⟨S, Set.finite_coe_iff.mp small, (definition_b_22_1_basis K S).mpr ⟨?_, ?_⟩⟩
    · exact (congrArg (span K) (Basis.range_ofVectorSpace K V).symm).trans
        (Basis.ofVectorSpace K V).span_eq
    · exact Basis.ofVectorSpaceIndex.linearIndependent K V
  · rintro ⟨S, finite, spans, _⟩
    exact Module.finite_def.mpr (Submodule.fg_def.mpr ⟨S, finite, spans⟩)
abbrev FiniteDimensionByExistenceOfAFiniteMinimalSpanningSet := definition_b_22_1_finite

theorem p293_l22 {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K V) :
    Fintype.card ι = finrank K V ∧ Fintype.card ι = Fintype.card κ :=
  ⟨(finrank_eq_card_basis b).symm, (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)⟩
abbrev AllFiniteBasesHaveTheDimensionAsTheirSize := @p293_l22

theorem definition_b_22_1_infinite (V : Type*) [AddCommGroup V] [Module K V] :
    ¬FiniteDimensional K V ↔ ¬∃ S : Set V, S.Finite ∧ span K S = ⊤ ∧
      ∀ T : Set V, T ⊂ S → span K T ≠ ⊤ :=
  not_congr (definition_b_22_1_finite K V)
abbrev InfiniteDimensionMeansNoFiniteBasis := definition_b_22_1_infinite

theorem example_b_22_2 (n : ℕ+) :
    finrank ℝ (Fin n.val → ℝ) = n.val ∧
    ∀ i j : Fin n.val, Pi.basisFun ℝ (Fin n.val) i j = if j = i then 1 else 0 := by
  refine ⟨(finrank_eq_card_basis (Pi.basisFun ℝ _)).trans (Fintype.card_fin _), ?_⟩
  intro i j
  by_cases same : j = i <;> simp [Pi.basisFun_apply, same]
abbrev StandardRealBasisHasOneUnitEntryPerVector := example_b_22_2

theorem p293_l40 (W : Submodule K V) : Module.rank K W ≤ Module.rank K V := W.rank_le
abbrev SubspaceRankCannotExceedAmbientRank := @p293_l40

theorem p293_l43 (V : Type*) [AddCommGroup V] [Module K V] :
    ∃ S : Set V, Nonempty (Basis S K V) := Basis.exists_basis K V
abbrev ExistenceOfAVectorSpaceBasisWithChoice := p293_l43

theorem example_b_22_5 (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∃ b : Basis (Fin (finrank K V)) K V, ∃ e : (Fin (finrank K V) → K) ≃ₗ[K] V,
      ∀ x, e x = ∑ i, x i • b i := by
  let b := Module.finBasis K V
  exact ⟨b, b.equivFun.symm, b.equivFun_symm_apply⟩
abbrev FiniteCoordinateSynthesisIsALinearIsomorphism := example_b_22_5

end OSearcoid.MetricSpaces.AppendixB
