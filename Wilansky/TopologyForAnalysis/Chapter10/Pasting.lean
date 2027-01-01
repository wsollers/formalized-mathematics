import Wilansky.TopologyForAnalysis.Chapter10.Families
import Wilansky.TopologyForAnalysis.Chapter05.Oscillation
import Wilansky.TopologyForAnalysis.Chapter05.SmallSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Topology Set Filter TopologicalSpace Chapter05
open scoped Function
variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def spike (x : ℝ) : ℝ := if x = 0 then 1 else 0

private theorem discontinuousSpike : ¬ Continuous spike := by
  intro continuous
  have equal : spike ⁻¹' Ioi (0 : ℝ) = {0} := by
    ext x; by_cases zero : x = 0 <;> simp [spike,zero]
  exact not_isOpen_singleton _ (equal ▸ isOpen_Ioi.preimage continuous)

theorem problem_10_2_6 : ∃ U : ℝ → Set ℝ, (⋃ i, U i) = univ ∧
    (∀ i, ContinuousOn spike (closure (U i))) ∧ ¬ Continuous spike := by
  refine ⟨fun x => {x},iUnion_eq_univ_iff.mpr (fun x => ⟨x,rfl⟩),?_,discontinuousSpike⟩
  intro x
  rw [closure_singleton]
  exact continuousOn_singleton _ _
abbrev SingletonPiecesCannotDetectDiscontinuity := problem_10_2_6

theorem problem_10_2_7 : ∃ U : Bool → Set ℝ, LocallyFinite U ∧ (⋃ i, U i) = univ ∧
    (∀ i, ContinuousOn spike (U i)) ∧ ¬ Continuous spike := by
  let U : Bool → Set ℝ := fun b => if b then {0} else {0}ᶜ
  refine ⟨U,locallyFinite_of_finite _,iUnion_eq_univ_iff.mpr ?_,?_,discontinuousSpike⟩
  · intro x
    by_cases zero : x = 0
    · exact ⟨true,zero⟩
    · exact ⟨false,zero⟩
  · rintro (_ | _)
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x outside =>
        if_neg (show x ≠ 0 from outside)
    · exact continuousOn_singleton _ _
abbrev TwoPiecesRequireClosureTests := problem_10_2_7

theorem problem_10_2_8 : ∃ family : Unit → Set ℝ, ∃ x : ℝ,
    (∀ N ∈ 𝓝 x, ∃ i, (family i ∩ N).Nonempty) ∧ ¬ FamilyAccumulation x family := by
  refine ⟨fun _ => {0},0,fun N near => ⟨(),0,rfl,mem_of_mem_nhds near⟩,?_⟩
  exact (p210_l26 _).mp (locallyFinite_of_finite _) _
abbrev EveryNeighborhoodHitsYetNoAccumulation := problem_10_2_8

-- The family covers `X` because of Errata Wilansky-068.
theorem problem_10_2_9_corrected (coarser : TopologicalSpace X) (family : ι → Set X)
    (finite : LocallyFinite family) (closed : ∀ i, IsClosed (family i))
    (cover : ⋃ i, family i = univ)
    (localOrder : ∀ i, (inferInstance : TopologicalSpace (family i)) ≤
      induced Subtype.val coarser) : (inferInstance : TopologicalSpace X) ≤ coarser := by
  apply continuous_id_iff_le.mp
  apply finite.continuous cover closed
  intro i
  apply continuousOn_iff_continuous_restrict.mpr
  exact (continuous_induced_dom (f := (Subtype.val : family i → X)) (t := coarser)).comp
    (continuous_id_iff_le.mpr (localOrder i))
abbrev CompareTopologiesOnClosedLocallyFiniteCover := @problem_10_2_9_corrected

theorem problem_10_2_9_counterexample :
    letI : TopologicalSpace Bool := ⊤
    ∃ family : Empty → Set Bool, LocallyFinite family ∧ (∀ i, IsClosed (family i)) ∧
      (∀ i, (inferInstance : TopologicalSpace (family i)) ≤ induced Subtype.val
        (⊥ : TopologicalSpace Bool)) ∧ ¬ (⊤ : TopologicalSpace Bool) ≤ ⊥ := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨Empty.elim,locallyFinite_of_finite _,fun i => i.elim,fun i => i.elim,fun order => ?_⟩
  have openPoint : IsOpen[⊤] ({true} : Set Bool) := order _ trivial
  rcases (isOpen_top_iff _).mp openPoint with empty | full
  · exact singleton_ne_empty _ empty
  · exact Bool.false_ne_true (show false ∈ ({true} : Set Bool) by rw [full]; trivial)
abbrev NoncoverCannotDetermineTopologyOrder := problem_10_2_9_counterexample

theorem problem_10_2_10 {S : Set X} (closed : IsClosed S) {U : ι → Set S}
    (finite : LocallyFinite U) : LocallyFinite (fun i => Subtype.val '' U i) := by
  intro x
  by_cases inside : x ∈ S
  · obtain ⟨N,near,few⟩ := finite ⟨x,inside⟩
    obtain ⟨V,around,within⟩ := (mem_nhds_subtype _ _ _).mp near
    refine ⟨V,around,few.subset ?_⟩
    rintro i ⟨_,⟨y,member,rfl⟩,hit⟩
    exact ⟨y,member,within hit⟩
  · refine ⟨Sᶜ,closed.isOpen_compl.mem_nhds inside,(finite_empty (α := ι)).subset ?_⟩
    rintro i ⟨_,⟨y,_,rfl⟩,missing⟩
    exact (missing y.property).elim
abbrev LocallyFiniteInClosedSubspace := @problem_10_2_10

theorem problem_10_2_103_a :
    (∀ n, IsClopen ({term n} : Set ↥ReciprocalSpace)) ∧
    Pairwise (fun i j => Disjoint ({term i} : Set ↥ReciprocalSpace) {term j}) ∧
    ¬ LocallyFinite (fun n => ({term n} : Set ↥ReciprocalSpace)) := by
  refine ⟨p091_l31,fun i j different => disjoint_singleton.mpr
    (fun equal => different (Chapter02.reciprocalDecreases.injective
      (congrArg Subtype.val equal))),fun finite => ?_⟩
  obtain ⟨N,near,few⟩ := finite tip
  obtain ⟨bound,upper⟩ := few.bddAbove
  obtain ⟨n,late,inside⟩ := ((eventually_gt_atTop bound).and (p091_l28.eventually near)).exists
  exact late.not_ge (upper ⟨term n,rfl,inside⟩)
abbrev DisjointClopenReciprocalsNotLocallyFinite := problem_10_2_103_a

theorem problem_10_2_103_b {family : ι → Set X} (opened : ∀ i, IsOpen (family i))
    (apart : Pairwise (Disjoint on family)) :
    IndexedDiscreteFamily (fun i => (Subtype.val : (⋃ j, family j) → X) ⁻¹' family i) := by
  intro x
  obtain ⟨i,hit⟩ := mem_iUnion.mp x.property
  refine ⟨_,((opened i).preimage continuous_subtype_val).mem_nhds hit,?_⟩
  rintro j ⟨y,left,nearLeft⟩ k ⟨z,right,nearRight⟩
  have same : j = i := Classical.byContradiction fun different =>
    disjoint_left.mp (apart different) left nearLeft
  exact same.trans (Classical.byContradiction fun different =>
    disjoint_left.mp (apart different) nearRight right)
abbrev DisjointOpenFamilyDiscreteInUnion := @problem_10_2_103_b

theorem problem_10_2_11 : ∃ S : Set ↥ReciprocalSpace, ∃ U : ℕ → Set S,
    LocallyFinite U ∧ ¬ LocallyFinite (fun n => Subtype.val '' U n) := by
  let family := fun n => ({term n} : Set ↥ReciprocalSpace)
  refine ⟨⋃ n, family n,_,discreteFinite (problem_10_2_103_b (family := family)
    (fun n => (p091_l31 n).2) problem_10_2_103_a.2.1),?_⟩
  have equal (n) : (Subtype.val : (⋃ i, family i) → ↥ReciprocalSpace) ''
      (Subtype.val ⁻¹' family n) = family n := by
    rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_self_of_subset_left
      (subset_iUnion family n)]
  simp_rw [equal]
  exact problem_10_2_103_a.2.2
abbrev NonclosedSubspaceCanLoseLocalFiniteness := problem_10_2_11

private theorem componentFamily (opened : ∀ x : X, IsOpen (connectedComponent x)) :
    IndexedDiscreteFamily (Subtype.val : range (@connectedComponent X _) → Set X) := by
  intro x
  refine ⟨_,(opened x).mem_nhds mem_connectedComponent,?_⟩
  rintro ⟨_,a,rfl⟩ ⟨p,left,first⟩ ⟨_,b,rfl⟩ ⟨q,right,second⟩
  exact Subtype.ext (((connectedComponent_eq left).trans (connectedComponent_eq first).symm).trans
    ((connectedComponent_eq second).trans (connectedComponent_eq right).symm))

theorem problem_10_2_104 [LocallyConnectedSpace X] :
    IndexedDiscreteFamily (Subtype.val : range (@connectedComponent X _) → Set X) :=
  componentFamily fun _ => isOpen_connectedComponent
abbrev LocallyConnectedComponentFamilyDiscrete := @problem_10_2_104

theorem problem_10_2_104_converse :
    IndexedDiscreteFamily (Subtype.val : range (@connectedComponent ↥InfiniteComb _) → Set ↥InfiniteComb) ∧
    ¬ LocallyConnectedSpace ↥InfiniteComb :=
  ⟨componentFamily fun x => (problem_5_2_115.1 x).2,problem_5_2_115.2⟩
abbrev DiscreteComponentsDoNotGiveLocalConnectedness := problem_10_2_104_converse

theorem problem_10_2_105 {U : ι → Set X} (cover : ⋃ i, U i = univ)
    (clopen : ∀ i, IsClopen (U i)) (_apart : Pairwise (Disjoint on U)) {f : X → Y}
    (pieces : ∀ i, ContinuousOn f (U i)) : Continuous f :=
  p211_l20 cover (fun i => (clopen i).2) pieces
abbrev GlueAcrossClopenPartition := @problem_10_2_105

theorem problem_10_2_106 [LocallyConnectedSpace X] {f : X → Y}
    (pieces : ∀ x, ContinuousOn f (connectedComponent x)) : Continuous f :=
  p211_l20 (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_connectedComponent⟩)
    (fun _ => isOpen_connectedComponent) pieces
abbrev GlueAcrossConnectedComponents := @problem_10_2_106

theorem problem_10_2_107 :
    ¬ IndexedDiscreteFamily (Subtype.val : range (@connectedComponent ↥ReciprocalSpace _) →
      Set ↥ReciprocalSpace) := by
  intro discrete
  obtain ⟨N,near,one⟩ := discrete tip
  apply example_5_2_6.2
  rw [isOpen_iff_mem_nhds]
  rintro _ rfl
  apply mem_of_superset near
  intro y hit
  have equal := one (x := ⟨connectedComponent tip,mem_range_self _⟩)
    (y := ⟨connectedComponent y,mem_range_self _⟩)
    ⟨tip,mem_connectedComponent,mem_of_mem_nhds near⟩ ⟨y,mem_connectedComponent,hit⟩
  rw [← example_5_2_6.1,show connectedComponent tip = connectedComponent y from
    congrArg Subtype.val equal]
  exact mem_connectedComponent
abbrev ReciprocalComponentsNotDiscrete := problem_10_2_107

end Wilansky.TopologyForAnalysis.Chapter10
