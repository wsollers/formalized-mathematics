import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Wilansky.TopologyForAnalysis.Chapter05.Connectedness
import Wilansky.TopologyForAnalysis.Chapter06.Graphs
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter10.Orders
import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Filter Set Topology TopologicalSpace Chapter04 Chapter05
variable {ι X : Type*} [TopologicalSpace X]

theorem p358_l18 (X : Type*) [Infinite X] : @PreconnectedSpace X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  apply p088_l62.mp
  rintro ⟨U,both,inhabited,proper⟩
  obtain ⟨x,inside,outside⟩ := p067_l26_meet both.2 both.1.isOpen_compl
    (nonempty_iff_ne_empty.mpr inhabited) (nonempty_compl.mpr proper)
  exact outside inside
abbrev InfiniteCofinitePreconnected := p358_l18

theorem p358_l29 (X : Type*) : @PreconnectedSpace X ⊤ := by
  letI : TopologicalSpace X := ⊤
  apply p088_l62.mp
  rintro ⟨U,both,inhabited,proper⟩
  exact proper ((isOpen_top_iff U).mp both.2 |>.resolve_left inhabited)
abbrev IndiscretePreconnected := p358_l29

theorem p359_l13 {Y : Type*} [TopologicalSpace Y] [CountablyCompactSpace X]
    [SeqCompactSpace Y] : CountablyCompactSpace (X × Y) := by
  apply Chapter07.theorem_7_1_2_ii.mpr
  intro sequence
  obtain ⟨y,indices,rising,converges⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n => (sequence n).2)
  obtain ⟨x,clusters⟩ := Chapter07.theorem_7_1_2_ii.mp (inferInstance : CountablyCompactSpace X)
    (fun n => (sequence (indices n)).1)
  refine ⟨(x,y),MapClusterPt.of_comp rising.tendsto_atTop ?_⟩
  apply mapClusterPt_iff_frequently.mpr
  intro N near
  rw [nhds_prod_eq] at near
  obtain ⟨U,first,V,second,small⟩ := mem_prod_iff.mp near
  exact ((mapClusterPt_iff_frequently.mp clusters U first).and_eventually
    (converges.eventually (eventually_mem_set.mpr second))).mono fun _ both => small both
abbrev CountablyCompactTimesSequentiallyCompact := @p359_l13

theorem p359_l11 {Y : Type*} [TopologicalSpace Y] [CountablyCompactSpace X]
    [CountablyCompactSpace Y] [FirstCountableTopology Y] [T2Space Y] :
    CountablyCompactSpace (X × Y) := p359_l13
abbrev CountablyCompactProductWithFirstCountableHausdorffFactor := @p359_l11

theorem p359_l15 {Y : Type*} [TopologicalSpace Y] [CountablyCompactSpace X]
    [CountablyCompactSpace Y] [SequentialSpace Y] [T2Space Y] :
    CountablyCompactSpace (X × Y) := p359_l13
abbrev CountablyCompactProductWithSequentialHausdorffFactor := @p359_l15

private theorem commonTails {J : Type*} [LinearOrder J] (F : J → Filter ℕ)
    (nested : Antitone F) (tails : ∀ j, F j ≤ atTop) (proper : ∀ j, (F j).NeBot) :
    (atTop ⊓ iInf F).NeBot := by
  cases isEmpty_or_nonempty J with
  | inl empty =>
    rw [iInf_of_empty F,inf_top_eq]
    infer_instance
  | inr inhabited =>
    obtain ⟨j⟩ := inhabited
    rw [inf_eq_right.mpr ((iInf_le F j).trans (tails j))]
    exact iInf_neBot_of_directed (fun i k => ⟨max i k,nested (le_max_left _ _),
      nested (le_max_right _ _)⟩) proper

open scoped Cardinal in
theorem p359_l44 (size : #ι ≤ ℵ₁) (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [∀ i, SeqCompactSpace (spaces i)] : CountablyCompactSpace (∀ i, spaces i) := by
  apply Chapter07.theorem_7_1_2_ii.mpr
  intro s
  obtain ⟨order,founded,small⟩ := Chapter10.problem_10_2_202 ι
  -- A sequence through the earlier filters only needs to exist at a
  -- single stage. The final common filter need not be countably generated.
  have select (i : ι) (F : Filter ℕ) :
      ∃ G : Filter ℕ, G ≤ F ∧ G.IsCountablyGenerated ∧
        (F.NeBot → F.IsCountablyGenerated → G.NeBot ∧
          ∃ x, Tendsto (fun n => s n i) G (𝓝 x)) := by
    by_cases usable : F.NeBot ∧ F.IsCountablyGenerated
    · obtain ⟨proper,generated⟩ := usable
      obtain ⟨row,limit⟩ := exists_seq_tendsto F
      obtain ⟨x,sub,increasing,converges⟩ :=
        SeqCompactSpace.tendsto_subseq (fun n => s (row n) i)
      exact ⟨Filter.map (row ∘ sub) atTop,limit.comp increasing.tendsto_atTop,inferInstance,
        fun _ _ => ⟨inferInstance,x,tendsto_map'_iff.mpr converges⟩⟩
    exact ⟨⊥,bot_le,inferInstance,fun proper generated => (usable ⟨proper,generated⟩).elim⟩
  let step (i : ι) (past : ∀ j, j < i → Filter ℕ) :=
    (select i (atTop ⊓ ⨅ j : Iio i, past j.val j.property)).choose
  let F := founded.wf.fix (C := fun _ : ι => Filter ℕ) step
  let prior (i : ι) := (atTop : Filter ℕ) ⊓ ⨅ j : Iio i, F j.val
  have spec (i : ι) : F i ≤ prior i ∧ (F i).IsCountablyGenerated ∧
      ((prior i).NeBot → (prior i).IsCountablyGenerated → (F i).NeBot ∧
        ∃ x, Tendsto (fun n => s n i) (F i) (𝓝 x)) := by
    have rule : F i = step i (fun j _ => F j) := founded.wf.fix_eq step i
    rw [rule]
    exact (select i (prior i)).choose_spec
  have tails (i) : F i ≤ atTop := (spec i).1.trans inf_le_left
  have nested : Antitone F := by
    intro i j le
    rcases le.lt_or_eq with earlier | rfl
    · exact (spec j).1.trans (inf_le_right.trans (iInf_le (fun k : Iio j => F k.val) ⟨i,earlier⟩))
    exact le_rfl
  have valid (i : ι) : (F i).NeBot ∧ ∃ x, Tendsto (fun n => s n i) (F i) (𝓝 x) := by
    induction i using founded.wf.induction
    rename_i k earlier
    haveI : Countable (Iio k) :=
      ((Cardinal.countable_iff_lt_aleph_one _).mpr ((small k).trans_le size)).to_subtype
    haveI : ∀ j : Iio k, (F j.val).IsCountablyGenerated := fun j => (spec j.val).2.1
    apply (spec k).2.2
    · exact commonTails (fun j : Iio k => F j.val) (fun _ _ le => nested le)
        (fun j => tails j.val) (fun j => (earlier j.val j.property).1)
    · unfold prior
      infer_instance
  choose x limit using fun i => (valid i).2
  haveI := commonTails F nested tails (fun i => (valid i).1)
  have converges : Tendsto s (atTop ⊓ iInf F) (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => (limit i).mono_left (inf_le_right.trans (iInf_le F i))
  exact ⟨x,converges.mapClusterPt.mono inf_le_left⟩
abbrev AlephOneProductOfSequentiallyCompactSpacesCountablyCompact := @p359_l44

theorem p360_l25 [Nontrivial X] [TotallyDisconnectedSpace X] : Disconnected X := by
  by_contra connected
  haveI := p088_l62.mp connected
  haveI : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  exact different (Subsingleton.elim x y)
abbrev NontrivialTotallyDisconnectedIsDisconnected := @p360_l25

theorem p360_l17 [Nontrivial X] [DiscreteTopology X] : Disconnected X := p360_l25
abbrev NontrivialDiscreteIsDisconnected := @p360_l17

theorem p364_l30 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Homogeneous G := by
  intro x y
  refine ⟨Homeomorph.mulLeft (y * x⁻¹),?_⟩
  change y * x⁻¹ * x = y
  simp [mul_assoc]
abbrev GroupTranslationsGiveHomogeneity := p364_l30

theorem p364_l33 : Homogeneous ℚ := by
  intro x y
  refine ⟨Homeomorph.addLeft (y - x),?_⟩
  exact sub_add_cancel y x
abbrev RationalTranslationsGiveHomogeneity := p364_l33

theorem p364_l35 : Homogeneous ↥Chapter01.IrrationalNumbers := by
  obtain ⟨operations,compatible⟩ := Chapter12.problem_12_1_112
  letI := operations
  letI := compatible
  intro x y
  exact ⟨Homeomorph.addLeft (y - x),sub_add_cancel y x⟩
abbrev IrrationalTranslationsGiveHomogeneity := p364_l35

section Products
variable (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]

theorem p364_l42 (transitive : ∀ i, Homogeneous (spaces i)) :
    Homogeneous (∀ i, spaces i) := by
  intro x y
  choose move carries using fun i => transitive i (x i) (y i)
  exact ⟨Homeomorph.piCongrRight move,funext carries⟩
abbrev CoordinatewiseHomogeneity := @p364_l42

theorem p376_l62 [Infinite ι] (noncompact : ∀ i, ¬ CompactSpace (spaces i)) :
    ¬ SigmaCompactSpace (∀ i, spaces i) := by
  intro cover
  obtain ⟨K,compact,full⟩ := SigmaCompactSpace_iff_exists_compact_covering.mp cover
  let indices := Infinite.natEmbedding ι
  let rank := Function.invFun indices
  have index : Function.LeftInverse rank indices := Function.leftInverse_invFun indices.injective
  -- At the nth chosen coordinate avoid the entire projection of the nth compact set.
  have avoids (i : ι) : ∃ x : spaces i, x ∉ Function.eval i '' K (rank i) := by
    by_contra! covers
    have projected : IsCompact (Function.eval i '' K (rank i)) :=
      (compact (rank i)).image (continuous_apply i)
    rw [eq_univ_of_forall covers] at projected
    exact noncompact i (isCompact_univ_iff.mp projected)
  choose point outside using avoids
  obtain ⟨n,hit⟩ := iUnion_eq_univ_iff.mp full point
  apply outside (indices n)
  rw [index n]
  exact ⟨point,hit,rfl⟩
abbrev InfiniteProductOfNoncompactSpacesNotSigmaCompact := @p376_l62

theorem p384_l50 [∀ i, TotallyDisconnectedSpace (spaces i)] :
    TotallyDisconnectedSpace (∀ i, spaces i) := by
  constructor
  intro S _ connected x member y other
  funext i
  exact (connected.image _ (continuous_apply i).continuousOn).subsingleton
    (mem_image_of_mem _ member) (mem_image_of_mem _ other)
abbrev TotallyDisconnectedByProjections := @p384_l50

theorem p385_l14 (unique : ∀ i, UniqueSequences (spaces i)) :
    UniqueSequences (∀ i, spaces i) := by
  intro sequence x y first second
  funext i
  exact unique i (fun n => sequence n i) (x i) (y i)
    (tendsto_pi_nhds.mp first i) (tendsto_pi_nhds.mp second i)
abbrev CoordinatewiseUniqueSequenceLimits := @p385_l14

end Products

theorem p380_l64 [Finite ι] (pieces : ι → Set X) (opened : ∀ i, IsOpen (pieces i))
    (cover : ⋃ i, pieces i = univ) [∀ i, T0Space (pieces i)] : T0Space X := by
  apply T0Space.of_open_cover
  intro x
  obtain ⟨i,member⟩ := mem_iUnion.mp (show x ∈ ⋃ i, pieces i by rw [cover]; exact mem_univ _)
  exact ⟨pieces i,member,opened i,inferInstance⟩
abbrev KolmogorovFromFiniteOpenCover := @p380_l64

theorem p381_l31 [Finite ι] (pieces : ι → Set X) (opened : ∀ i, IsOpen (pieces i))
    (cover : ⋃ i, pieces i = univ) [∀ i, T1Space (pieces i)] : T1Space X := by
  apply t1Space_iff_exists_open.mpr
  intro x y different
  obtain ⟨i,inside⟩ := mem_iUnion.mp (show x ∈ ⋃ i, pieces i by rw [cover]; trivial)
  by_cases other : y ∈ pieces i
  · let a : pieces i := ⟨x,inside⟩
    let b : pieces i := ⟨y,other⟩
    obtain ⟨U,openU,contains,excludes⟩ := t1Space_iff_exists_open.mp
      (inferInstance : T1Space (pieces i)) (show a ≠ b from fun equal =>
        different (congrArg Subtype.val equal))
    refine ⟨Subtype.val '' U,(opened i).isOpenMap_subtype_val _ openU,⟨a,contains,rfl⟩,?_⟩
    rintro ⟨p,member,equal⟩
    exact excludes ((show p = b from Subtype.ext equal) ▸ member)
  · exact ⟨_,opened i,inside,other⟩
abbrev ClosedPointsFromFiniteOpenCover := @p381_l31

theorem p384_l54 [TotallyDisconnectedSpace X] (S : Set X) : TotallyDisconnectedSpace S :=
  inferInstance
abbrev TotallyDisconnectedSubspaces := @p384_l54

theorem p385_l17 (unique : UniqueSequences X) (S : Set X) : UniqueSequences S := by
  intro sequence x y first second
  exact Subtype.ext (unique (fun n => (sequence n).val) x y
    ((continuous_subtype_val.tendsto x).comp first)
    ((continuous_subtype_val.tendsto y).comp second))
abbrev UniqueSequenceLimitsOnSubspaces := @p385_l17

theorem p385_l18 {fine coarse : TopologicalSpace X} (refines : fine ≤ coarse)
    (unique : @UniqueSequences X coarse) : @UniqueSequences X fine := by
  intro sequence x y first second
  exact unique sequence x y (first.mono_right (nhds_mono refines)) (second.mono_right (nhds_mono refines))
abbrev UniqueSequenceLimitsUnderRefinement := @p385_l18

end Wilansky.TopologyForAnalysis.Appendix
