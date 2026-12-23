import Wilansky.TopologyForAnalysis.Chapter05.Connectedness
import Wilansky.TopologyForAnalysis.Chapter04.FiniteSpaces
import Wilansky.TopologyForAnalysis.Chapter02.SeparationExamples
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.GDelta.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology Chapter02 Chapter04
variable {X : Type*} [TopologicalSpace X] {A B S : Set X}

def p093_l52 (A B : Set X) := Disjoint A (closure B) ∧ Disjoint (closure A) B
abbrev Separated := @p093_l52

theorem problem_5_2_5_a (inside : A ∪ B ⊆ S) :
    Separated (((↑) : S → X) ⁻¹' A) (((↑) : S → X) ⁻¹' B) ↔ Separated A B := by
  have restrict (U : Set X) (subset : U ⊆ S) :
      ((↑) : S → X) '' (((↑) : S → X) ⁻¹' U) = U := by
    ext x; exact ⟨fun ⟨y,member,equal⟩ => equal ▸ member,
      fun member => ⟨⟨x,subset member⟩,member,rfl⟩⟩
  simp only [Separated,p093_l52,disjoint_left,mem_preimage,closure_subtype,
    restrict A (subset_union_left.trans inside),restrict B (subset_union_right.trans inside)]
  constructor
  · rintro ⟨left,right⟩
    exact ⟨fun {x} first => @left ⟨x,inside (.inl first)⟩ first,
      fun {x} first second => @right ⟨x,inside (.inr second)⟩ first second⟩
  · rintro ⟨left,right⟩
    exact ⟨fun {x} => @left x.val,fun {x} => @right x.val⟩
abbrev SeparationIndependentOfAmbientSpace := @problem_5_2_5_a

private theorem separationOfCover (cover : A ∪ B = univ) :
    Separated A B ↔ Disjoint A B ∧ IsClopen A := by
  have complement (apart : Disjoint A B) : B = Aᶜ := by
    ext x
    exact ⟨fun member other => disjoint_left.1 apart other member,fun outside =>
      (show x ∈ A ∪ B by rw [cover]; trivial).resolve_left outside⟩
  constructor
  · rintro ⟨left,right⟩
    have apart := left.mono_right subset_closure
    have closed : IsClosed A := closure_eq_iff_isClosed.1 (Subset.antisymm
      (fun x member => (show x ∈ A ∪ B by rw [cover]; trivial).resolve_right
        (disjoint_left.1 right member)) subset_closure)
    have closedB : IsClosed B := closure_eq_iff_isClosed.1 (Subset.antisymm
      (fun x member => (show x ∈ A ∪ B by rw [cover]; trivial).resolve_left
        (disjoint_left.1 left.symm member)) subset_closure)
    rw [complement apart] at closedB
    exact ⟨apart,closed,isClosed_compl_iff.1 closedB⟩
  · rintro ⟨apart,clopen⟩
    have closedB : IsClosed B := by rw [complement apart]; exact clopen.2.isClosed_compl
    exact ⟨by rwa [closedB.closure_eq],by rwa [clopen.1.closure_eq]⟩
abbrev SeparatedCoverHasClopenSide := @separationOfCover

theorem problem_5_2_5_b : Separated A B ↔ Disjoint A B ∧
    IsClopen (((↑) : ↥(A ∪ B) → X) ⁻¹' A) := by
  rw [← problem_5_2_5_a (S := A ∪ B) Subset.rfl,separationOfCover]
  · apply and_congr_left
    intro _
    simp only [disjoint_left,mem_preimage]
    exact ⟨fun apart {x} left right => @apart ⟨x,.inl left⟩ left right,
      fun apart {x} => @apart x.val⟩
  · rw [← preimage_union]
    exact eq_univ_of_forall fun x => x.property
abbrev SeparationByRelativeClopenPiece := @problem_5_2_5_b

theorem problem_5_2_6 : Disconnected X ↔
    ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧ Separated A B := by
  constructor
  · rintro ⟨A,both,left,right⟩
    exact ⟨A,Aᶜ,nonempty_iff_ne_empty.2 left,nonempty_compl.2 right,union_compl_self A,
      (separationOfCover (union_compl_self A)).2 ⟨disjoint_compl_right,both⟩⟩
  · rintro ⟨A,B,left,⟨x,right⟩,cover,apart⟩
    obtain ⟨disjoint,both⟩ := (separationOfCover cover).1 apart
    exact ⟨A,both,left.ne_empty,fun full => disjoint_left.1 disjoint
      (show x ∈ A by rw [full]; trivial) right⟩
abbrev SeparatedCoverCriterion := @problem_5_2_6

theorem problem_5_2_1_a (cover : A ∪ B = univ) (left : A.Nonempty) (right : B.Nonempty)
    (apart : Disjoint (closure A) (closure B)) : Disconnected X :=
  problem_5_2_6.2 ⟨A,B,left,right,cover,apart.mono_left subset_closure,
    apart.mono_right subset_closure⟩
abbrev DisjointClosuresDisconnect := @problem_5_2_1_a

theorem problem_5_2_1_b : ∃ A B : Set ℝ, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧
    Disjoint (closure A) B ∧ ¬ Disconnected ℝ :=
  ⟨Iic 0,Ioi 0,⟨0,mem_Iic.mpr le_rfl⟩,⟨1,mem_Ioi.mpr zero_lt_one⟩,Iic_union_Ioi,
    by
      rw [isClosed_Iic.closure_eq]
      exact disjoint_left.2 fun _ below above => (mem_Ioi.mp above).not_ge (mem_Iic.mp below),
    p088_l62.2 example_5_2_2⟩
abbrev OneSidedClosureAvoidanceInsufficient := problem_5_2_1_b

theorem problem_5_2_2 : Disconnected ℚ := by
  by_contra connected
  letI := p088_l62.1 connected
  exact zero_ne_one (α := ℚ) (subsingleton_of_preconnected_totallyDisconnected.elim _ _)
abbrev RationalLineDisconnected := problem_5_2_2

theorem problem_5_2_3 : LocallyConnectedSpace X ↔
    ∀ x : X, (𝓝 x).HasBasis (fun U => U ∈ 𝓝 x ∧ IsPreconnected U) id :=
  locallyConnectedSpace_iff_connected_basis
abbrev ConnectedNeighborhoodBasis := @problem_5_2_3

theorem problem_5_2_9_a [PreconnectedSpace X] [T1Space X] [Nontrivial X] (x : X) :
    Dense ({x}ᶜ : Set X) := by
  apply dense_compl_singleton_iff_not_open.2
  intro opened
  obtain ⟨y,different⟩ := exists_ne x
  have full := IsClopen.eq_univ ⟨isClosed_singleton,opened⟩ (singleton_nonempty x)
  exact different (show y ∈ ({x} : Set X) by rw [full]; trivial)
abbrev ConnectedClosedPointsNoIsolatedPoints := @problem_5_2_9_a

theorem problem_5_2_9_b : @PreconnectedSpace Bool (ExcludedPointTopology true) ∧
    ¬ @Dense Bool (ExcludedPointTopology true) {false}ᶜ := by
  letI := ExcludedPointTopology true
  constructor
  · apply preconnectedSpace_iff_clopen.2
    intro U both
    by_cases inside : true ∈ U
    · exact .inr (both.2 inside)
    · exact .inl (compl_univ_iff.1 (both.1.isOpen_compl inside))
  · intro dense
    have opened : IsOpen ({false} : Set Bool) := fun impossible => by contradiction
    exact dense_compl_singleton_iff_not_open.1 dense opened
abbrev ExcludedPointConnectedWithIsolatedPoint := problem_5_2_9_b

theorem problem_5_2_102_a (inside : A ⊆ B) (adherent : B ⊆ closure A)
    (connected : IsPreconnected A) : IsPreconnected B := connected.subset_closure inside adherent
abbrev IntermediateClosureConnected := @problem_5_2_102_a

theorem problem_5_2_102_b (split : Disconnected X) (dense : Dense A) : ¬ IsPreconnected A :=
  fun connected => p088_l62.2 (preconnectedSpace_iff_univ.2
    (connected.subset_closure (subset_univ _) (fun x _ => dense x))) split
abbrev DenseSubspaceInheritsDisconnection := @problem_5_2_102_b

private theorem otherComponents (x : X) :
    (connectedComponent x)ᶜ = ⋃₀ (range (@connectedComponent X _) \ {connectedComponent x}) := by
  ext y
  constructor
  · intro outside
    exact ⟨connectedComponent y,⟨mem_range_self y,fun equal =>
      outside (connectedComponent_eq_iff_mem.1 equal)⟩,mem_connectedComponent⟩
  · rintro ⟨_,⟨⟨z,rfl⟩,different⟩,inside⟩ member
    exact different ((connectedComponent_eq inside).trans (connectedComponent_eq member).symm)

theorem problem_5_2_103_a (finite : (range (@connectedComponent X _)).Finite) (x : X) :
    IsOpen (connectedComponent x) := by
  rw [← isClosed_compl_iff,otherComponents,sUnion_eq_biUnion]
  apply finite.sdiff.isClosed_biUnion
  rintro _ ⟨⟨z,rfl⟩,_⟩; exact isClosed_connectedComponent
abbrev FiniteComponentsOpen := @problem_5_2_103_a

theorem problem_5_2_103_b (countable : (range (@connectedComponent X _)).Countable)
    (x : X) : IsGδ (connectedComponent x) := by
  let others := range (@connectedComponent X _) \ {connectedComponent x}
  letI : Countable others := countable.mono sdiff_subset
  have union : (connectedComponent x)ᶜ = ⋃ U : others, U.val :=
    (otherComponents x).trans sUnion_eq_iUnion
  have representation : connectedComponent x = ⋂ U : others, U.valᶜ := by
    rw [← compl_iUnion,← union,compl_compl]
  rw [representation]
  apply IsGδ.iInter
  rintro ⟨_,⟨⟨z,rfl⟩,_⟩⟩
  exact isClosed_connectedComponent.isOpen_compl.isGδ
abbrev CountableComponentsAreGDelta := @problem_5_2_103_b

theorem problem_5_2_106 {family : Set (Set X)} (each : ∀ U ∈ family, IsPreconnected U)
    (linked : ∀ U ∈ family, ∀ V ∈ family, U ≠ V → ¬ Separated U V) :
    IsPreconnected (⋃₀ family) := by
  apply isPreconnected_of_forall_pair
  rintro x ⟨U,left,first⟩ y ⟨V,right,second⟩
  refine ⟨U ∪ V,union_subset (subset_sUnion_of_mem left) (subset_sUnion_of_mem right),
    .inl first,.inr second,?_⟩
  by_cases equal : U = V
  · rw [equal,union_self]; exact each _ right
  have merge {P Q : Set X} (first : IsPreconnected P) (second : IsPreconnected Q)
      (touch : ¬ Disjoint P (closure Q)) : IsPreconnected (P ∪ Q) := by
    obtain ⟨z,member,limit⟩ := not_disjoint_iff.1 touch
    have enlarged := second.subset_closure (subset_insert z Q) (insert_subset limit subset_closure)
    have whole := first.union z member (mem_insert _ _) enlarged
    rwa [union_insert,insert_eq_of_mem (mem_union_left Q member)] at whole
  by_cases disjoint : Disjoint U (closure V)
  · rw [union_comm]
    exact merge (each _ right) (each _ left) fun other =>
      linked _ left _ right equal ⟨disjoint,other.symm⟩
  exact merge (each _ left) (each _ right) disjoint
abbrev PairwiseNonseparatedUnion := @problem_5_2_106

def p094_l37 (x y : X) := ∃ A : Set X, IsPreconnected A ∧ x ∈ A ∧ y ∈ A
abbrev JoinedByConnectedSet := @p094_l37
theorem problem_5_2_107_a : Equivalence (@JoinedByConnectedSet X _) := by
  refine ⟨fun x => ⟨{x},isPreconnected_singleton,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨U,connected,left,right⟩; exact ⟨U,connected,right,left⟩
  · rintro x y z ⟨U,first,left,middle⟩ ⟨V,second,shared,right⟩
    exact ⟨U ∪ V,first.union y middle shared second,.inl left,.inr right⟩
abbrev ConnectedJoiningEquivalence := @problem_5_2_107_a
theorem problem_5_2_107_b (x : X) : {y | JoinedByConnectedSet x y} = connectedComponent x := by
  ext y
  exact ⟨fun ⟨_,connected,left,right⟩ => connected.subset_connectedComponent left right,
    fun member => ⟨_,isPreconnected_connectedComponent,mem_connectedComponent,member⟩⟩
abbrev JoiningClassesAreComponents := @problem_5_2_107_b

end Wilansky.TopologyForAnalysis.Chapter05
