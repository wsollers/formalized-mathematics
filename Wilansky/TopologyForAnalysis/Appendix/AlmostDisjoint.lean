import Wilansky.TopologyForAnalysis.Appendix.BranchSpaces
import Wilansky.TopologyForAnalysis.Appendix.RealcompactSets
import Wilansky.TopologyForAnalysis.Appendix.Separability
import Wilansky.TopologyForAnalysis.Chapter07.Maximality
import Wilansky.TopologyForAnalysis.Chapter08.FiniteTests
import Wilansky.TopologyForAnalysis.Chapter08.Recovery
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Cardinal Chapter02 Chapter04 Chapter08 Chapter10
open scoped Cardinal

namespace Psi

-- On the original tree the digits eventually stabilize along each branch.
-- Height distinguishes the isolated nodes, even when their digit strings agree.
private theorem treeReal {s : Set ℕ → Set ℕ} [T35Space (Psi s)] (read : ℕ → Finset ℕ)
    (stable : ∀ a k, ∀ᶠ n in atTop, n ∈ s a → (k ∈ read n ↔ k ∈ a)) :
    Realcompact (Psi s) := by
  classical
  let bits : Psi s → ℕ → ℝ
    | tip a, k => if k ∈ a then 1 else 0
    | node n, k => if k ∈ read n then 1 else 0
  have continuous : Continuous bits := by
    apply continuous_pi
    intro k
    apply continuous_def.mpr
    intro U opened a hit
    filter_upwards [stable a k] with n agrees member
    change (if k ∈ a then (1 : ℝ) else 0) ∈ U at hit
    change (if k ∈ read n then (1 : ℝ) else 0) ∈ U
    simpa only [agrees member] using hit
  let label : C(Psi s, ℝ × (ℕ → ℝ)) :=
    ⟨fun x => (height s x,bits x),(heightContinuous s).prodMk continuous⟩
  apply realcompactOfInjection label
  · rintro (a | n) (b | m) same
    · apply congrArg tip
      ext k
      have agree := congrFun (congrArg Prod.snd same) k
      change (if k ∈ a then (1 : ℝ) else 0) = (if k ∈ b then 1 else 0) at agree
      by_cases ha : k ∈ a <;> by_cases hb : k ∈ b <;> simp [ha,hb] at agree ⊢
    · exact ((reciprocalPositive m).ne (congrArg Prod.fst same)).elim
    · exact ((reciprocalPositive n).ne' (congrArg Prod.fst same)).elim
    · exact congrArg node (reciprocalDecreases.injective (congrArg Prod.fst same))
  · intro S
    haveI : SecondCountableTopology S := Chapter05.problem_5_3_1_a S
    haveI : LindelofSpace S := inferInstance
    exact theorem_8_6_3

theorem treeExample : ∃ s : Set ℕ → Set ℕ,
    T35Space (Psi s) ∧ Realcompact (Psi s) ∧ ¬ T4Space (Psi s) := by
  obtain ⟨s,many,apart,read,stable⟩ := separatedBranches
  haveI := tychonoff apart
  refine ⟨s,inferInstance,treeReal read stable,fun normal => ?_⟩
  haveI : SeparableSpace (Psi s) :=
    ⟨nodes s,countable_range (node (s := s)),nodesDense many⟩
  have bound := Chapter05.example_5_3_3_bound (tipsClosed s)
    (isDiscrete_iff_discreteTopology.mpr (tipsDiscrete s))
  let embed (a : Set ℕ) : tips s := ⟨tip a,mem_range_self a⟩
  have unique : Function.Injective embed := fun _ _ same => tip.inj (congrArg Subtype.val same)
  exact bound.not_ge (mk_set_nat.symm.trans_le (mk_le_of_injective unique))

private def admissible (F : Set (Set ℕ)) :=
  (∀ A ∈ F, A.Infinite) ∧ F.Pairwise (fun A B => (A ∩ B).Finite)

-- Keep all the original branches so a finite maximal family is impossible.
private theorem maximalFamily :
    ∃ F : Set (Set ℕ), F.Infinite ∧ admissible F ∧
      ∀ A : Set ℕ, A.Infinite → ∃ B ∈ F, (A ∩ B).Infinite := by
  obtain ⟨s,many,apart,_⟩ := separatedBranches
  have unique : Function.Injective s := by
    intro a b same
    by_contra different
    exact many a (by simpa only [← same,inter_self] using apart different)
  have initial : admissible (range s) := by
    constructor
    · rintro _ ⟨a,rfl⟩; exact many a
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
      exact apart (fun same => ne (congrArg s same))
  have upper (C : Set (Set (Set ℕ))) (inside : C ⊆ {F | admissible F})
      (chain : IsChain (· ⊆ ·) C) (_ : C.Nonempty) :
      ∃ F ∈ {F | admissible F}, ∀ G ∈ C, G ⊆ F := by
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun _ member => subset_sUnion_of_mem member⟩
    · rintro A ⟨G,member,hit⟩
      exact (show admissible G from inside member).1 A hit
    · rintro A ⟨G,left,first⟩ B ⟨H,right,second⟩ ne
      obtain ⟨K,member,g,h⟩ := chain.directedOn _ left _ right
      exact (show admissible K from inside member).2 (g first) (h second) ne
  obtain ⟨F,includes,maximal⟩ := zorn_subset_nonempty {F | admissible F} upper _ initial
  have valid : admissible F := maximal.1
  refine ⟨F,(infinite_range_of_injective unique).mono includes,valid,?_⟩
  intro A large
  by_contra none
  have finite (B : Set ℕ) (member : B ∈ F) : (A ∩ B).Finite :=
    Classical.byContradiction fun infinite => none ⟨B,member,infinite⟩
  have bigger : admissible (insert A F) := by
    refine ⟨?_,valid.2.insert fun B member _ => ⟨finite B member,?_⟩⟩
    · rintro B (rfl | hit)
      · exact large
      · exact valid.1 B hit
    · rw [inter_comm]; exact finite B member
  have member : A ∈ F := maximal.2 bigger (subset_insert A F) (mem_insert A F)
  exact large (by simpa only [inter_self] using finite A member)

abbrev branches (F : Set (Set ℕ)) := (Subtype.val : F → Set ℕ)

private theorem maximalPseudo {F : Set (Set ℕ)} (valid : admissible F)
    (meets : ∀ A : Set ℕ, A.Infinite → ∃ B ∈ F, (A ∩ B).Infinite) :
    Pseudocompact (Psi (branches F)) := by
  by_contra failure
  obtain ⟨f,unbounded⟩ := p212_l45 failure
  have dense := nodesDense (s := branches F) (fun i => valid.1 _ i.property)
  have high (k : ℕ) : ∃ n, (k : ℝ) < f (node n) := by
    obtain ⟨x,above⟩ := unbounded k
    have opened : IsOpen {x | (k : ℝ) < f x} := isOpen_lt continuous_const f.continuous
    obtain ⟨_,⟨n,rfl⟩,hit⟩ := dense.exists_mem_open opened ⟨x,above⟩
    exact ⟨n,hit⟩
  choose pick large using high
  have infinite : (range pick).Infinite := by
    intro finite
    obtain ⟨b,bound⟩ := (finite.image (fun n => f (node n))).bddAbove
    obtain ⟨k,above⟩ := exists_nat_gt b
    exact (above.trans (large k)).not_ge (bound (mem_image_of_mem _ (mem_range_self k)))
  obtain ⟨B,member,common⟩ := meets _ infinite
  let i : F := ⟨B,member⟩
  obtain ⟨k,above⟩ := exists_nat_gt (f (tip i))
  have opened : IsOpen {x | f x < (k : ℝ)} := isOpen_lt f.continuous continuous_const
  have often : ∃ᶠ n in atTop, n ∈ range pick ∩ B :=
    Nat.frequently_atTop_iff_infinite.mpr common
  have avoids := ((finite_Iic k).image pick).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at avoids
  obtain ⟨_,⟨⟨m,rfl⟩,hit⟩,near,outside⟩ :=
    (often.and_eventually ((opened i above).and avoids)).exists
  have later : k < m := lt_of_not_ge fun early => outside ⟨m,early,rfl⟩
  exact ((show (k : ℝ) < m by exact_mod_cast later).trans (large m)).not_ge
    (show f (node (pick m)) < (k : ℝ) from near hit).le

theorem maximalExample : ∃ F : Set (Set ℕ), F.Infinite ∧ T35Space (Psi (branches F)) ∧
    Pseudocompact (Psi (branches F)) ∧ ¬ CountablyCompactSpace (Psi (branches F)) := by
  obtain ⟨F,large,valid,meets⟩ := maximalFamily
  haveI : Infinite F := large.to_subtype
  refine ⟨F,large,tychonoff ?_,maximalPseudo valid meets,notCountablyCompact _⟩
  intro i j ne
  exact valid.2 i.property j.property (fun same => ne (Subtype.ext same))

theorem tipsReal (F : Set (Set ℕ)) : Realcompact (tips (branches F)) := by
  letI := tipsDiscrete (branches F)
  let e := Equiv.ofInjective (tip (s := branches F)) (fun _ _ same => tip.inj same)
  exact problem_8_6_111 ((mk_le_of_injective
    (Subtype.val_injective.comp e.symm.injective)).trans_eq mk_set_nat)

end Psi

open Psi

theorem p359_l81 : ∃ (X : Type) (_ : TopologicalSpace X),
    Pseudocompact X ∧ FirstCountableTopology X ∧ T35Space X ∧ ¬ CountablyCompactSpace X := by
  obtain ⟨F,_,separated,bounded,failure⟩ := maximalExample
  exact ⟨Psi (branches F),inferInstance,bounded,inferInstance,separated,failure⟩
abbrev FirstCountablePseudocompactNotCountablyCompact := p359_l81

theorem p372_l97 : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ Pseudocompact X ∧
    ∃ S : Set X, IsContinuousZeroSet S ∧ ¬ Pseudocompact S := by
  obtain ⟨F,large,separated,bounded,_⟩ := maximalExample
  let s := branches F
  refine ⟨Psi s,inferInstance,separated,bounded,tips s,tipsZero s,fun pseudo => ?_⟩
  haveI : Infinite F := large.to_subtype
  letI := tipsDiscrete s
  haveI : CompactSpace (tips s) := problem_8_6_1_pseudo (tipsReal F) pseudo
  have many : (tips s).Infinite := infinite_range_of_injective
    (f := tip (s := s)) (fun _ _ h => tip.inj h)
  exact many (Set.finite_coe_iff.mp finite_of_compact_of_discrete)
abbrev PseudocompactSpaceWithNonpseudocompactZeroSet := p372_l97

theorem p374_l80 : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ ¬ Realcompact X ∧
    ∃ A B : Set X, A ∪ B = Set.univ ∧ DiscreteTopology A ∧ Realcompact A ∧
      DiscreteTopology B ∧ Realcompact B ∧ B.Countable ∧ B.Infinite := by
  obtain ⟨F,_,separated,bounded,failure⟩ := maximalExample
  let s := branches F
  letI := separated
  letI := nodesDiscrete s
  haveI : Countable (nodes s) := (countable_range (node (s := s))).to_subtype
  refine ⟨Psi s,inferInstance,separated,fun real => ?_,tips s,nodes s,?_,tipsDiscrete s,
    tipsReal F,nodesDiscrete s,theorem_8_6_3,countable_range _,
    infinite_range_of_injective (f := node (s := s)) (fun _ _ h => node.inj h)⟩
  · haveI := problem_8_6_1_pseudo real bounded
    exact failure inferInstance
  · apply eq_univ_of_forall
    rintro (i | n)
    · exact .inl (mem_range_self i)
    · exact .inr (mem_range_self n)
abbrev TwoDiscreteRealcompactPiecesNeedNotGiveRealcompactness := p374_l80

theorem p383_l53 : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ Realcompact X ∧
    (∀ S : Set X, Realcompact S) ∧ ¬ T4Space X := by
  obtain ⟨s,separated,real,failure⟩ := treeExample
  letI := separated
  exact ⟨Psi s,inferInstance,separated,real,problem_8_6_4 real (fun _ => allDelta _),failure⟩
abbrev HereditarilyRealcompactNeedNotBeNormal := p383_l53

theorem p383_l57 : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ Realcompact X ∧
    ¬ T4Space X ∧ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ RegularParacompact (F n)) ∧
      ⋃ n, F n = Set.univ := by
  obtain ⟨s,separated,real,failure⟩ := treeExample
  exact ⟨Psi s,inferInstance,separated,real,failure,closedCover s⟩
abbrev ClosedParacompactCoverOfNonnormalRealcompactSpace := p383_l57

theorem p383_l79 : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
    (∀ F : Set X, IsClosed F → IsGδ F) ∧ ¬ T4Space X := by
  obtain ⟨s,separated,_,failure⟩ := treeExample
  exact ⟨Psi s,inferInstance,separated,fun F _ => allDelta F,failure⟩
abbrev ClosedGDeltaPropertyNeedNotGiveNormality := p383_l79

end Wilansky.TopologyForAnalysis.Appendix
