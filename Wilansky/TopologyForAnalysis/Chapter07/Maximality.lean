import Wilansky.TopologyForAnalysis.Chapter03.Chains
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Zorn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Submodule
variable {X : Type*}

theorem p150_l27 (P : Type*) [Preorder P] : ∃ C : Set P, IsMaxChain (· < ·) C := by
  obtain ⟨C, maximal, _⟩ := (show IsChain (· < ·) (∅ : Set P) from IsChain.empty).exists_maxChain
  exact ⟨C, maximal⟩
abbrev HausdorffMaximalChain := p150_l27

theorem p150_l29 [Preorder X] [Countable X] : ∃ C : Set X, IsMaxChain (· < ·) C :=
  Chapter03.problem_3_3_11
abbrev CountablePosetsHaveMaximalChains := @p150_l29

theorem problem_7_3_102_hint [Preorder X] {C : Set X} (maximal : IsMaxChain (· < ·) C)
    {x : X} (upper : x ∈ upperBounds C) : IsMax x := by
  intro y larger
  by_contra failure
  have strict := lt_of_le_not_ge larger failure
  have same : C = insert y C := maximal.2
    (maximal.1.insert fun _ member _ => .inr ((upper member).trans_lt strict)) (subset_insert y C)
  exact failure (upper (same.symm ▸ mem_insert y C))
abbrev MaximalChainUpperBoundIsMaximal := @problem_7_3_102_hint

theorem problem_7_3_102 [Preorder X] (bounded : ∀ C : Set X, IsChain (· < ·) C → BddAbove C) :
    ∃ x : X, IsMax x := by
  obtain ⟨C, maximal⟩ := p150_l27 X
  obtain ⟨x, upper⟩ := bounded C maximal.1
  exact ⟨x, problem_7_3_102_hint maximal upper⟩
abbrev ZornFromMaximalChain := @problem_7_3_102

def problem_7_3_103_def (property : Set X → Prop) :=
  ∀ S, property S ↔ ∀ T ⊆ S, T.Finite → property T
abbrev FiniteCharacter := @problem_7_3_103_def

theorem problem_7_3_103_a (S : Set X) : FiniteCharacter (fun T => Disjoint T S) := by
  intro A
  exact ⟨fun apart _ inside _ => apart.mono_left inside,
    fun all => disjoint_left.2 fun x member meets =>
      disjoint_left.1 (all _ (singleton_subset_iff.2 member) (finite_singleton x)) rfl meets⟩
abbrev DisjointnessHasFiniteCharacter := @problem_7_3_103_a

theorem problem_7_3_103_b (S : Set X) : FiniteCharacter (fun T => T ⊆ S) := by
  intro A
  exact ⟨fun inside _ sub _ => sub.trans inside, fun all x member =>
    all _ (singleton_subset_iff.2 member) (finite_singleton x) rfl⟩
abbrev InclusionHasFiniteCharacter := @problem_7_3_103_b

-- The property has finite character exactly when `X` is finite because of Errata Wilansky-034.
theorem problem_7_3_103_c_corrected : FiniteCharacter (@Set.Finite X) ↔ Finite X := by
  constructor
  · intro character
    exact finite_univ_iff.1 ((character univ).2 (fun _ _ finite => finite))
  · intro finite S
    exact ⟨fun _ _ _ small => small, fun _ => S.toFinite⟩
abbrev FinitenessTestRequiresFiniteUniverse := @problem_7_3_103_c_corrected

theorem problem_7_3_103_c_counterexample : FiniteCharacter (@Set.Finite Unit) :=
  problem_7_3_103_c_corrected.2 inferInstance
abbrev FiniteCharacterOnSingleton := problem_7_3_103_c_counterexample

theorem problem_7_3_201 {property : Set X → Prop} (character : FiniteCharacter property)
    (possible : ∃ S, property S) : ∃ S, Maximal property S := by
  obtain ⟨initial, holds⟩ := possible
  have unionHolds (chain : Set (Set X)) (inside : chain ⊆ {A | property A})
      (ordered : IsChain (· ⊆ ·) chain) (inhabited : chain.Nonempty) : property (⋃₀ chain) := by
    apply (character _).2
    intro small included finite
    obtain ⟨A, member, subset⟩ :=
      DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion inhabited ordered.directedOn finite included
    exact (character A).1 (inside member) _ subset finite
  obtain ⟨largest, _, maximal⟩ := zorn_subset_nonempty {A | property A}
    (fun chain inside ordered inhabited =>
      ⟨⋃₀ chain, unionHolds chain inside ordered inhabited, fun _ member => subset_sUnion_of_mem member⟩)
    initial holds
  exact ⟨largest, maximal⟩
abbrev TukeyMaximalSet := @problem_7_3_201

section Bases
variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

theorem problem_7_3_202 : FiniteCharacter (LinearIndepOn K (id : V → V)) :=
  fun S => ⟨fun independent _ inside _ => independent.mono inside, linearIndepOn_of_finite S⟩
abbrev IndependenceHasFiniteCharacter := @problem_7_3_202

abbrev problem_7_3_203_def (S : Set V) := {b : Module.Basis S K V // ∀ x, b x = x.val}
abbrev HamelBasisOn := @problem_7_3_203_def

private theorem maximalGivesBasis {S : Set V} (maximal : Maximal (LinearIndepOn K id) S) :
    Nonempty (HamelBasisOn K V S) := by
  have spans : (⊤ : Submodule K V) ≤ span K S := by
    intro x _
    by_contra outside
    have member : x ∈ S := maximal.2 (maximal.1.id_insert outside)
      (subset_insert x S) (mem_insert x S)
    exact outside (subset_span member)
  exact ⟨⟨Module.Basis.mk maximal.1.linearIndependent_restrict
    (by simpa [Set.restrict] using spans), fun _ => Module.Basis.mk_apply _ _ _⟩⟩

theorem problem_7_3_203_a : ∃ S : Set V, Nonempty (HamelBasisOn K V S) := by
  let independent := {S : Set V | LinearIndepOn K id S}
  have bounded : ∀ C : Set independent, IsChain (· < ·) C → BddAbove C := by
    intro C chain
    have weak : IsChain (· ≤ ·) C := chain.mono_rel fun _ _ => le_of_lt
    let parts := fun i : C => i.val.val
    have ordered : Directed (· ⊆ ·) parts := by
      intro i j
      obtain ⟨k, member, first, second⟩ := weak.directedOn _ i.property _ j.property
      exact ⟨⟨k, member⟩, first, second⟩
    exact ⟨⟨⋃ i, parts i, linearIndepOn_iUnion_of_directed ordered
      (fun i => i.val.property)⟩, fun A member => subset_iUnion parts ⟨A, member⟩⟩
  obtain ⟨S, maximal⟩ := problem_7_3_102 bounded
  exact ⟨S.val, maximalGivesBasis K V ⟨S.property, fun T valid larger =>
    maximal (b := (⟨T, valid⟩ : independent)) larger⟩⟩
abbrev HamelBasisViaMaximalChains := problem_7_3_203_a

theorem problem_7_3_203_b : ∃ S : Set V, Nonempty (HamelBasisOn K V S) := by
  obtain ⟨S, maximal⟩ := problem_7_3_201 (problem_7_3_202 K V)
    ⟨∅, linearIndepOn_empty K (id : V → V)⟩
  exact ⟨S, maximalGivesBasis K V maximal⟩
abbrev HamelBasisViaFiniteCharacter := problem_7_3_203_b
end Bases

theorem problem_7_3_204 {ι : Type*} (family : ι → Type*) (inhabited : ∀ i, Nonempty (family i)) :
    Nonempty (∀ i, family i) := by
  let partialChoice := fun S : Set (Sigma family) => ∀ i (x y : family i),
    Sigma.mk i x ∈ S → Sigma.mk i y ∈ S → x = y
  have character : FiniteCharacter partialChoice := by
    intro S
    refine ⟨fun unique T inside _ i x y left right => unique i x y (inside left) (inside right),
      fun localChoice i x y left right => ?_⟩
    have selected := localChoice {⟨i,x⟩, ⟨i,y⟩}
      (insert_subset left (singleton_subset_iff.2 right)) (by simp)
    exact selected i x y (by simp) (by simp)
  obtain ⟨graph, maximal⟩ := problem_7_3_201 character
    ⟨∅, fun _ _ _ missing => (notMem_empty _ missing).elim⟩
  have total (i : ι) : ∃ x : family i, Sigma.mk i x ∈ graph := by
    by_contra! absent
    obtain ⟨x⟩ := inhabited i
    have larger : partialChoice (insert ⟨i,x⟩ graph) := by
      intro j y z first second
      by_cases same : j = i
      · subst j
        simp [absent] at first second
        exact first.trans second.symm
      · exact maximal.1 j y z
          (first.resolve_left fun equal => same (congrArg Sigma.fst equal))
          (second.resolve_left fun equal => same (congrArg Sigma.fst equal))
    exact absent x (maximal.2 larger (subset_insert _ _) (mem_insert _ _))
  exact ⟨fun i => (total i).choose⟩
abbrev ChoiceProductInhabited := @problem_7_3_204

end Wilansky.TopologyForAnalysis.Chapter07
