import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Wilansky.TopologyForAnalysis.Chapter10.Pasting
import Wilansky.TopologyForAnalysis.Chapter10.Metrization
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Data.Set.Finite.Powerset

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Metric Chapter02
variable {X ι J : Type*} [TopologicalSpace X]

private theorem enlarge [ParacompactSpace X] {F : J → Set X} (finite : LocallyFinite F)
    (closed : ∀ j, IsClosed (F j)) :
    ∃ V : J → Set X, (∀ j, IsOpen (V j)) ∧ LocallyFinite V ∧ ∀ j, F j ⊆ V j := by
  choose N near _ incident using p211_l30 finite closed
  obtain ⟨U,opened,covers,localCover,inside⟩ := precise_refinement (fun x => interior (N x))
    (fun _ => isOpen_interior) (iUnion_eq_univ_iff.mpr fun x =>
      ⟨x,mem_interior_iff_mem_nhds.mpr (near x)⟩)
  let V := fun j => ⋃ x ∈ F j, U x
  refine ⟨V,fun j => isOpen_iUnion fun x => isOpen_iUnion fun _ => opened x,?_,?_⟩
  · intro y
    obtain ⟨W,around,few⟩ := localCover y
    refine ⟨W,around,(few.biUnion fun x _ => finite.point_finite x).subset ?_⟩
    rintro j ⟨z,hit,small⟩
    obtain ⟨x,member,belongs⟩ := mem_iUnion₂.mp hit
    exact mem_iUnion₂.mpr ⟨x,⟨z,belongs,small⟩,member⟩
  · intro j y member
    obtain ⟨x,hit⟩ := iUnion_eq_univ_iff.mp covers y
    exact mem_iUnion₂.mpr ⟨x,incident x j ⟨y,member,interior_subset (inside x hit)⟩,hit⟩

section Cover
variable [Finite ι] (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
  (cover : ∀ x, ∃ i, x ∈ pieces i)

private def simultaneous (U : ∀ i, Set (pieces i)) : Set X :=
  (⋃ i, Subtype.val '' (U i)ᶜ)ᶜ

private theorem simultaneousIff {U : ∀ i, Set (pieces i)} {x : X} :
    x ∈ simultaneous pieces U ↔ ∀ i (hit : x ∈ pieces i), (⟨x,hit⟩ : pieces i) ∈ U i := by
  constructor
  · intro outside i hit
    exact Classical.byContradiction fun missing => outside
      (mem_iUnion.mpr ⟨i,⟨x,hit⟩,missing,rfl⟩)
  · intro inside bad
    obtain ⟨i,y,missing,rfl⟩ := mem_iUnion.mp bad
    exact missing (inside i y.property)

include closed in
private theorem simultaneousOpen {U : ∀ i, Set (pieces i)} (opened : ∀ i, IsOpen (U i)) :
    IsOpen (simultaneous pieces U) :=
  (isClosed_iUnion_of_finite fun i =>
    (closed i).isClosedMap_subtype_val _ (opened i).isClosed_compl).isOpen_compl

include closed cover in
theorem separatedNhdsOfFiniteClosedCover {A B : Set X}
    (separate : ∀ i, SeparatedNhds ((Subtype.val : pieces i → X) ⁻¹' A)
      (Subtype.val ⁻¹' B)) : SeparatedNhds A B := by
  unfold SeparatedNhds at separate
  choose U V first second contains includes disjoint using separate
  refine ⟨_,_,simultaneousOpen pieces closed first,simultaneousOpen pieces closed second,
    fun _ member => (simultaneousIff pieces).mpr fun i _ => contains i member,
    fun _ member => (simultaneousIff pieces).mpr fun i _ => includes i member, disjoint_left.mpr ?_⟩
  intro x inLeft inRight
  obtain ⟨i,hit⟩ := cover x
  exact disjoint_left.mp (disjoint i) ((simultaneousIff pieces).mp inLeft i hit)
    ((simultaneousIff pieces).mp inRight i hit)

include closed cover in
theorem normalSpaceOfFiniteClosedCover (normal : ∀ i, NormalSpace (pieces i)) :
    NormalSpace X := by
  haveI := normal
  constructor
  intro A B left right apart
  apply separatedNhdsOfFiniteClosedCover pieces closed cover
  intro i
  exact normal_separation (left.preimage continuous_subtype_val) (right.preimage continuous_subtype_val)
    (Disjoint.preimage _ apart)

include closed cover in
private theorem regularUnion (regular : ∀ i, RegularSpace (pieces i))
    (normal : ∀ i, NormalSpace (pieces i)) : RegularSpace X := by
  haveI := regular
  haveI : R0Space X := by
    constructor
    constructor
    intro x y specializes
    obtain ⟨i,hit⟩ := cover x
    have inside := closure_minimal (singleton_subset_iff.mpr hit) (closed i)
      (specializes_iff_mem_closure.mp specializes)
    have inducing : IsInducing (Subtype.val : pieces i → X) := IsEmbedding.subtypeVal.isInducing
    have relative : (⟨x,hit⟩ : pieces i) ⤳ ⟨y,inside⟩ := inducing.specializes_iff.mp specializes
    exact inducing.specializes_iff.mpr relative.symm
  haveI := normalSpaceOfFiniteClosedCover pieces closed cover normal
  infer_instance

include closed cover in
private theorem enlargeUnion (para : ∀ i, ParacompactSpace (pieces i))
    {F : J → Set X} (finite : LocallyFinite F) (closedF : ∀ j, IsClosed (F j)) :
    ∃ V : J → Set X, (∀ j, IsOpen (V j)) ∧ LocallyFinite V ∧ ∀ j, F j ⊆ V j := by
  haveI := para
  choose U opened localCover contains using fun i => enlarge
    (finite.preimage_continuous (continuous_subtype_val (p := (· ∈ pieces i))))
    (fun j => (closedF j).preimage continuous_subtype_val)
  let V := fun j => simultaneous pieces (fun i => U i j)
  refine ⟨V,fun j => simultaneousOpen pieces closed (fun i => opened i j),?_,
    fun j _ hit => (simultaneousIff pieces).mpr fun i _ => contains i j hit⟩
  intro x
  choose N near few using fun i => problem_10_2_10 (closed i) (localCover i) x
  refine ⟨⋂ i, N i,iInter_mem.mpr near,(finite_iUnion few).subset ?_⟩
  rintro j ⟨y,member,nearby⟩
  obtain ⟨i,hit⟩ := cover y
  exact mem_iUnion.mpr ⟨i,y,⟨⟨y,hit⟩,(simultaneousIff pieces).mp member i hit,rfl⟩,
    mem_iInter.mp nearby i⟩
end Cover

private theorem patternLayer {collection : Set (Set X)}
    (finite : LocallyFinite (Subtype.val : collection → Set X))
    (closed : ∀ U : collection, IsClosed U.val)
    (V : collection → Set X) (opened : ∀ U, IsOpen (V U))
    (few : LocallyFinite V) (contains : ∀ U, U.val ⊆ V U) :
    ∃ layer : Set (Set X), LocallyFinite (Subtype.val : layer → Set X) ∧
      (∀ W ∈ layer, IsOpen W) ∧ ∀ x, ∃ W ∈ layer, x ∈ W ∧
        ∀ y ∈ W, ∀ U : collection, y ∈ U.val → x ∈ U.val := by
  classical
  let region := fun pattern : Finset collection =>
    (⋂ U ∈ pattern, V U) \ (⋃ U : {U : collection // U ∉ pattern}, U.val.val)
  refine ⟨range region,LocallyFinite.on_range ?_,?_,?_⟩
  · intro x
    obtain ⟨N,near,hits⟩ := few x
    refine ⟨N,near,hits.toFinset.powerset.finite_toSet.subset ?_⟩
    rintro pattern ⟨y,inside,nearby⟩
    exact Finset.mem_powerset.mpr fun U member => hits.mem_toFinset.mpr
      ⟨y,mem_iInter₂.mp inside.1 U member,nearby⟩
  · rintro _ ⟨pattern,rfl⟩
    exact (isOpen_biInter_finset fun U _ => opened U).sdiff
      ((finite.comp_injective (Subtype.val_injective (p := fun U : collection => U ∉ pattern))).isClosed_iUnion
        fun U => closed U.val)
  · intro x
    have incident := finite.point_finite x
    refine ⟨_,mem_range_self incident.toFinset,⟨mem_iInter₂.mpr fun U hit =>
      contains U (incident.mem_toFinset.mp hit),?_⟩,?_⟩
    · intro bad
      obtain ⟨U,hit⟩ := mem_iUnion.mp bad
      exact U.property (incident.mem_toFinset.mpr hit)
    · intro y inside U member
      exact incident.mem_toFinset.mp (Classical.byContradiction fun missing =>
        inside.2 (mem_iUnion.mpr ⟨⟨U,missing⟩,member⟩))

theorem problem_10_3_202 [Finite ι] (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ∀ x, ∃ i, x ∈ pieces i) (compatible : ∀ i, PseudoMetrizableSpace (pieces i)) :
    PseudoMetrizableSpace X := by
  classical
  haveI := compatible
  letI : ∀ i, PseudoMetricSpace (pieces i) := fun i => pseudoMetrizableSpacePseudoMetric _
  haveI : RegularSpace X := regularUnion pieces closed cover
    (fun _ => inferInstance) (fun _ => inferInstance)
  choose F closedF covers finite small using fun (n : ℕ) i =>
    problem_10_2_125 (X := pieces i) ⟨inferInstance,inferInstance⟩
      (fun x => ball x (reciprocal n)) (fun _ => isOpen_ball)
      (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_ball_self (reciprocalPositive n)⟩)
  let blocks := fun n i => range fun z => Subtype.val '' F n i z
  let collection := fun n => ⋃ i, blocks n i
  have localized (n) : LocallyFinite (Subtype.val : collection n → Set X) :=
    example_10_2_4_union (blocks := blocks n) fun i =>
      (problem_10_2_10 (closed i) (finite n i)).on_range
  have sealed (n) (U : collection n) : IsClosed U.val := by
    obtain ⟨i,z,eq⟩ := mem_iUnion.mp U.property
    rw [← eq]
    exact (closed i).isClosedMap_subtype_val _ (closedF n i z)
  choose V opened few contains using fun n => enlargeUnion pieces closed cover
    (fun _ => inferInstance) (localized n) (sealed n)
  choose layers localLayers opens star using fun n =>
    patternLayer (localized n) (sealed n) (V n) (opened n) (few n) (contains n)
  refine theorem_10_3_1.mpr ⟨inferInstance,⋃ n, layers n,
    isTopologicalBasis_of_isOpen_of_nhds ?_ ?_,layers,rfl,localLayers⟩
  · intro W member
    obtain ⟨n,hit⟩ := mem_iUnion.mp member
    exact opens n W hit
  · intro x N hit openN
    have eventual (i) : ∀ᶠ n : ℕ in atTop, ∀ z, x ∈ Subtype.val '' F n i z →
        Subtype.val '' F n i z ⊆ N := by
      by_cases member : x ∈ pieces i
      · obtain ⟨radius,positive,inside⟩ := Metric.isOpen_iff.mp
          (openN.preimage continuous_subtype_val) (⟨x,member⟩ : pieces i) hit
        obtain ⟨k,tiny⟩ := smallReciprocal (half_pos positive)
        filter_upwards [eventually_ge_atTop k] with n later z incident
        obtain ⟨center,within⟩ := small n i z
        have atPoint : (⟨x,member⟩ : pieces i) ∈ F n i z := by
          obtain ⟨point,belongs,same⟩ := incident
          exact (show point = ⟨x,member⟩ from Subtype.ext same) ▸ belongs
        rintro _ ⟨y,belongs,rfl⟩
        apply inside
        have short := (reciprocalDecreases.antitone later).trans_lt tiny
        apply mem_ball.mpr
        apply (dist_triangle_right y (⟨x,member⟩ : pieces i) center).trans_lt
        exact (add_lt_add ((mem_ball.mp (within belongs)).trans short)
          ((mem_ball.mp (within atPoint)).trans short)).trans_eq (add_halves radius)
      · exact .of_forall fun _ _ incident => False.elim (member (by
          obtain ⟨point,_,same⟩ := incident; exact same ▸ point.property))
    obtain ⟨n,smallAtPoint⟩ := (eventually_all.mpr eventual).exists
    obtain ⟨W,basic,around,controls⟩ := star n x
    refine ⟨W,mem_iUnion.mpr ⟨n,basic⟩,around,fun y nearby => ?_⟩
    obtain ⟨i,member⟩ := cover y
    obtain ⟨z,belongs⟩ := iUnion_eq_univ_iff.mp (covers n i) ⟨y,member⟩
    let U : collection n := ⟨Subtype.val '' F n i z,mem_iUnion.mpr ⟨i,mem_range_self _⟩⟩
    have inCell : y ∈ U.val := ⟨⟨y,member⟩,belongs,rfl⟩
    exact smallAtPoint i z (controls y nearby U inCell) inCell
abbrev FiniteClosedUnionPseudometrizable := @problem_10_3_202

end Wilansky.TopologyForAnalysis.Chapter10
