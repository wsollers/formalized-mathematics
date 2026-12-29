import Wilansky.TopologyForAnalysis.Chapter02.Condensation
import Wilansky.TopologyForAnalysis.Chapter06.SmallDeletions
import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Mathlib.Topology.DiscreteSubset

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter01 Chapter02 Chapter05 Chapter06

theorem p387_l24 : range ((↑) : ℚ → ℝ) ∪ IrrationalNumbers = univ := by
  apply eq_univ_of_forall
  intro x
  exact em (x ∈ range ((↑) : ℚ → ℝ))
abbrev RationalAndIrrationalPartition := p387_l24

theorem p387_l26 {S : Set ℝ} (large : ¬ S.Countable) :
    ∃ x ∈ S, x ∈ CondensationPoints S := by
  obtain ⟨basis,countable,_,generates⟩ := exists_countable_basis ℝ
  let patches := {U ∈ basis | (U ∩ S).Countable}
  have few : patches.Countable := countable.mono (sep_subset _ _)
  have thin : (⋃ U ∈ patches, U ∩ S).Countable := few.biUnion fun _ member => member.2
  by_contra noPoint
  apply large
  apply thin.mono
  intro x inside
  have fails : ¬ ∀ V ∈ 𝓝 x, ¬ (V ∩ S).Countable := fun condenses =>
    noPoint ⟨x,inside,condenses⟩
  push Not at fails
  obtain ⟨V,near,small⟩ := fails
  obtain ⟨U,member,contains,bound⟩ := generates.mem_nhds_iff.mp near
  have smaller : U ∩ S ⊆ V ∩ S := fun _ both => ⟨bound both.1,both.2⟩
  exact mem_biUnion (show U ∈ patches from ⟨member,small.mono smaller⟩) ⟨contains,inside⟩
abbrev UncountableRealSetCondensesAtOneOfItsPoints := @p387_l26

theorem p387_l31 {S : Set ℝ} {x : ℝ} (condenses : x ∈ CondensationPoints S)
    {U : Set ℝ} (near : U ∈ @nhds ℝ refinedReal x) : ¬ (U ∩ S).Countable := by
  have neighborhoods : @nhds ℝ refinedReal x =
      @nhds ℝ (CocountableTopology ℝ) x ⊓ 𝓝 x :=
    @nhds_inf ℝ (CocountableTopology ℝ) inferInstance x
  rw [neighborhoods,mem_inf_iff] at near
  obtain ⟨A,coNear,B,ordinary,rfl⟩ := near
  obtain ⟨V,small,opened,member⟩ := (@mem_nhds_iff ℝ (CocountableTopology ℝ) _ _).mp coNear
  intro thin
  apply condenses B ordinary
  refine (thin.union (opened ⟨x,member⟩)).mono ?_
  rintro y ⟨inB,inS⟩
  exact (em (y ∈ V)).elim (fun inV => .inl ⟨⟨small inV,inB⟩,inS⟩) Or.inr
abbrev CondensationSurvivesCountableDeletions := @p387_l31

theorem p387_l33 {S : Set ℝ} (discrete : @IsDiscrete ℝ refinedReal S) : S.Countable := by
  by_contra large
  obtain ⟨x,inside,condenses⟩ := p387_l26 large
  obtain ⟨U,opened,isolates⟩ :=
    (@isDiscrete_iff_forall_mem_exists_isOpen ℝ refinedReal S).mp discrete x inside
  have member : x ∈ U := (show x ∈ U ∩ S by rw [isolates]; rfl).1
  apply p387_l31 condenses (@IsOpen.mem_nhds ℝ refinedReal x U opened member)
  rw [isolates]
  exact countable_singleton x
abbrev CountableDiscreteSubspacesAfterCountableDeletions := @p387_l33

theorem p379_l99 (X : Type*) [Uncountable X] :
    ¬ @SeparableSpace X (CocountableTopology X) := by
  letI := CocountableTopology X
  intro separable
  obtain ⟨S,small,dense⟩ := exists_countable_dense X
  have closed : IsClosed S := isOpen_compl_iff.mp fun _ => by rw [compl_compl]; exact small
  have full : S = univ := closed.closure_eq.symm.trans dense.closure_eq
  exact not_countable_univ (full ▸ small)
abbrev UncountableCocountableSpacesNonseparable := p379_l99

theorem p379_l92 : @T2Space ℝ refinedReal ∧
    (∀ S : Set ℝ, @IsDiscrete ℝ refinedReal S → S.Countable) ∧
    @Pseudofinite ℝ refinedReal ∧ (∀ x : ℝ, @IsGδ ℝ refinedReal {x}) ∧
    ¬ @SeparableSpace ℝ refinedReal := by
  refine ⟨t2Space_antitone inf_le_right (inferInstance : T2Space ℝ),fun _ => p387_l33,
    problem_6_2_110_c.1,problem_6_2_110_c.2,?_⟩
  letI := refinedReal
  intro separable
  exact p379_l99 ℝ (problem_5_3_8_a (show refinedReal ≤ CocountableTopology ℝ from inf_le_left))
abbrev CountableDiscreteSubspacesDoNotEnsureSeparability := p379_l92

theorem p379_l67 : @HereditarilyLindelofSpace ℝ refinedReal ∧ @T2Space ℝ refinedReal ∧
    ¬ @SeparableSpace ℝ refinedReal :=
  ⟨@HereditarilyLindelofSpace.mk ℝ refinedReal (fun S _ => refinedRealLindelof S),
    p379_l92.1,p379_l92.2.2.2.2⟩
abbrev HereditarilyLindelofHausdorffNonseparableLine := p379_l67

theorem p379_l11 :
    (∀ {ι : Type*} (U : ι → Set ℝ), Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ i, IsOpen[refinedReal] (U i)) → (∀ i, (U i).Nonempty) → Countable ι) ∧
    ¬ @SeparableSpace ℝ refinedReal := by
  refine ⟨?_,p379_l67.2.2⟩
  letI := refinedReal
  haveI := p379_l67.1
  intro ι U apart opened inhabited
  obtain ⟨J,few,cover⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i)).elim_countable_subcover
    U opened Subset.rfl
  apply countable_univ_iff.mp
  apply few.mono
  intro i _
  obtain ⟨x,hit⟩ := inhabited i
  obtain ⟨j,chosen,also⟩ := mem_iUnion₂.mp (cover (mem_iUnion.mpr ⟨i,hit⟩))
  have same : i = j := Classical.byContradiction fun different =>
    disjoint_left.mp (apart different) hit also
  exact same.symm ▸ chosen
abbrev CountableChainConditionWithoutSeparability := @p379_l11

theorem p366_l105 (X : Type*) : @LindelofSpace X (CocountableTopology X) := by
  letI := CocountableTopology X
  refine ⟨isLindelof_of_countable_subcover ?_⟩
  intro ι U opened cover
  choose select hit using fun x => mem_iUnion.mp (cover (mem_univ x))
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨∅,countable_empty,fun x => isEmptyElim x⟩
  | inr inhabited =>
    obtain ⟨a⟩ := inhabited
    have small : ((U (select a))ᶜ).Countable := opened _ ⟨a,hit a⟩
    refine ⟨insert (select a) (select '' (U (select a))ᶜ),(small.image _).insert _,?_⟩
    intro x _
    by_cases covered : x ∈ U (select a)
    · exact mem_biUnion (mem_insert _ _) covered
    · exact mem_biUnion (mem_insert_of_mem _ (mem_image_of_mem _ covered)) (hit x)
abbrev CocountableSpacesLindelof := p366_l105

theorem p387_l50 {X : Type*} [TopologicalSpace X] [SeparableSpace X]
    (large : ¬ LindelofSpace X) :
    ∃ S : Set X, S.Countable ∧ Dense S ∧ LindelofSpace S ∧ ¬ IsLindelof (closure S) := by
  obtain ⟨S,small,dense⟩ := exists_countable_dense X
  haveI := small.to_subtype
  refine ⟨S,small,dense,inferInstance,?_⟩
  rw [dense.closure_eq,isLindelof_univ_iff]
  exact large
abbrev DenseLindelofSubsetWithNonLindelofClosure := @p387_l50

theorem p387_l73 {X : Type*} [TopologicalSpace X] [T2Space X] [SequentialSpace X]
    {K : Set X} (small : IsCountablyCompact K) : IsClosed K :=
  isSeqClosed_iff_isClosed.mp (problem_5_4_109 small)
abbrev SequentialHausdorffCountablyCompactSetsClosed := @p387_l73

theorem p382_l23 {X : Type*} [TopologicalSpace X] [T2Space X] [SequentialSpace X]
    (localBase : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsCountablyCompact K) :
    T3Space X := by
  haveI : RegularSpace X := by
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x U near
    obtain ⟨K,contains,bound,small⟩ := localBase x U near
    exact ⟨K,contains,p387_l73 small,bound⟩
  infer_instance
abbrev SequentialHausdorffRegularityFromCountablyCompactBases := @p382_l23

end Wilansky.TopologyForAnalysis.Appendix
