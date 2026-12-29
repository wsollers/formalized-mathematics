import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Wilansky.TopologyForAnalysis.Chapter10.Pasting
import Wilansky.TopologyForAnalysis.Chapter10.Metrization
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Data.Set.Finite.Powerset

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Metric Chapter02
variable {X ι J : Type*} [TopologicalSpace X]

theorem enlargeLocallyFiniteClosed [ParacompactSpace X] {F : J → Set X} (finite : LocallyFinite F)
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
variable (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
  (cover : ∀ x, ∃ i, x ∈ pieces i) (sparse : LocallyFinite pieces)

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

include closed sparse in
private theorem simultaneousOpen {U : ∀ i, Set (pieces i)} (opened : ∀ i, IsOpen (U i)) :
    IsOpen (simultaneous pieces U) := by
  have finite : LocallyFinite (fun i => Subtype.val '' (U i)ᶜ) :=
    sparse.subset fun i => image_subset_iff.mpr fun y _ => y.property
  exact (finite.isClosed_iUnion fun i =>
    (closed i).isClosedMap_subtype_val _ (opened i).isClosed_compl).isOpen_compl

include closed cover sparse in
private theorem separatedOnPieces {A B : Set X}
    (separate : ∀ i, SeparatedNhds ((Subtype.val : pieces i → X) ⁻¹' A)
      (Subtype.val ⁻¹' B)) : SeparatedNhds A B := by
  unfold SeparatedNhds at separate
  choose U V first second contains includes disjoint using separate
  refine ⟨_,_,simultaneousOpen pieces closed sparse first,simultaneousOpen pieces closed sparse second,
    fun _ member => (simultaneousIff pieces).mpr fun i _ => contains i member,
    fun _ member => (simultaneousIff pieces).mpr fun i _ => includes i member, disjoint_left.mpr ?_⟩
  intro x inLeft inRight
  obtain ⟨i,hit⟩ := cover x
  exact disjoint_left.mp (disjoint i) ((simultaneousIff pieces).mp inLeft i hit)
    ((simultaneousIff pieces).mp inRight i hit)

include closed cover sparse in
theorem normalSpaceOfLocallyFiniteClosedCover (normal : ∀ i, NormalSpace (pieces i)) :
    NormalSpace X := by
  haveI := normal
  constructor
  intro A B left right apart
  apply separatedOnPieces pieces closed cover sparse
  intro i
  exact normal_separation (left.preimage continuous_subtype_val) (right.preimage continuous_subtype_val)
    (Disjoint.preimage _ apart)

include closed cover sparse in
theorem regularSpaceOfLocallyFiniteClosedCover (regular : ∀ i, RegularSpace (pieces i)) :
    RegularSpace X := by
  haveI := regular
  constructor
  intro F x closedF outside
  have apart : Disjoint ({x} : Set X) F := disjoint_singleton_left.mpr outside
  have separated : SeparatedNhds {x} F := by
    apply separatedOnPieces pieces closed cover sparse
    intro i
    exact SeparatedNhds.of_isCompact_isClosed
      ((finite_singleton x).preimage (Subtype.val_injective (p := (· ∈ pieces i))).injOn).isCompact
      (closedF.preimage continuous_subtype_val) (apart.preimage _)
  simpa only [nhdsSet_singleton] using separated.disjoint_nhdsSet.symm

include sparse in
private theorem locallyFiniteBlocks {blocks : ι → Set (Set X)}
    (finite : ∀ i, LocallyFinite (Subtype.val : blocks i → Set X))
    (inside : ∀ i, ∀ U ∈ blocks i, U ⊆ pieces i) :
    LocallyFinite (Subtype.val : (⋃ i, blocks i) → Set X) := by
  intro x
  obtain ⟨N,around,few⟩ := sparse x
  choose U near hits using fun i => finite i x
  let active := {i | (pieces i ∩ N).Nonempty}
  refine ⟨N ∩ ⋂ i ∈ active, U i,inter_mem around ((biInter_mem few).mpr fun i _ => near i),?_⟩
  have total := few.biUnion fun i _ => (hits i).image Subtype.val
  apply (total.preimage (Subtype.val_injective (p := (· ∈ ⋃ i, blocks i))).injOn).subset
  rintro V ⟨y,member,inN,nearby⟩
  obtain ⟨i,basic⟩ := mem_iUnion.mp V.property
  have activeI : i ∈ active := ⟨y,inside i _ basic member,inN⟩
  exact mem_iUnion₂.mpr ⟨i,activeI,⟨V.val,basic⟩,⟨y,member,mem_iInter₂.mp nearby i activeI⟩,rfl⟩

include closed cover sparse in
private theorem enlargeUnion (para : ∀ i, ParacompactSpace (pieces i))
    {F : J → Set X} (finite : LocallyFinite F) (closedF : ∀ j, IsClosed (F j)) :
    ∃ V : J → Set X, (∀ j, IsOpen (V j)) ∧ LocallyFinite V ∧ ∀ j, F j ⊆ V j := by
  haveI := para
  choose U opened localCover contains using fun i => enlargeLocallyFiniteClosed
    (finite.preimage_continuous (continuous_subtype_val (p := (· ∈ pieces i))))
    (fun j => (closedF j).preimage continuous_subtype_val)
  let V := fun j => simultaneous pieces (fun i => U i j)
  refine ⟨V,fun j => simultaneousOpen pieces closed sparse (fun i => opened i j),?_,
    fun j _ hit => (simultaneousIff pieces).mpr fun i _ => contains i j hit⟩
  intro x
  obtain ⟨W,around,active⟩ := sparse x
  choose N near few using fun i => problem_10_2_10 (closed i) (localCover i) x
  refine ⟨W ∩ ⋂ i ∈ {i | (pieces i ∩ W).Nonempty}, N i,
    inter_mem around ((biInter_mem active).mpr fun i _ => near i),
    (active.biUnion fun i _ => few i).subset ?_⟩
  rintro j ⟨y,member,inW,nearby⟩
  obtain ⟨i,hit⟩ := cover y
  have meets : (pieces i ∩ W).Nonempty := ⟨y,hit,inW⟩
  exact mem_iUnion₂.mpr ⟨i,meets,y,⟨⟨y,hit⟩,(simultaneousIff pieces).mp member i hit,rfl⟩,
    mem_iInter₂.mp nearby i meets⟩

include closed cover sparse in
theorem paracompactOfLocallyFiniteClosedCover (para : ∀ i, RegularParacompact (pieces i)) :
    RegularParacompact X := by
  refine ⟨regularSpaceOfLocallyFiniteClosedCover pieces closed cover sparse (fun i => (para i).1),⟨?_⟩⟩
  intro α U opened covers
  have restricted (i : ι) : ⋃ a, (Subtype.val : pieces i → X) ⁻¹' U a = univ := by
    rw [← preimage_iUnion,covers,preimage_univ]
  choose F sealed full finite refines using fun i => problem_10_2_125 (para i)
    (fun a => Subtype.val ⁻¹' U a) (fun a => (opened a).preimage continuous_subtype_val) (restricted i)
  let blocks := fun i => range fun z => Subtype.val '' F i z
  let cells := ⋃ i, blocks i
  have localized : LocallyFinite (Subtype.val : cells → Set X) := by
    apply locallyFiniteBlocks pieces sparse (blocks := blocks)
      (fun i => (problem_10_2_10 (closed i) (finite i)).on_range)
    rintro i _ ⟨z,rfl⟩ _ ⟨y,_,rfl⟩
    exact y.property
  have closedCells (C : cells) : IsClosed C.val := by
    obtain ⟨i,z,same⟩ := mem_iUnion.mp C.property
    rw [← same]
    exact (closed i).isClosedMap_subtype_val _ (sealed i z)
  have parent (C : cells) : ∃ a, C.val ⊆ U a := by
    obtain ⟨i,z,same⟩ := mem_iUnion.mp C.property
    obtain ⟨a,inside⟩ := refines i z
    rw [← same]
    exact ⟨a,image_subset_iff.mpr inside⟩
  choose index small using parent
  obtain ⟨V,openV,few,contains⟩ := enlargeUnion pieces closed cover sparse
    (fun i => (para i).2) localized closedCells
  refine ⟨↥cells,fun C => V C ∩ U (index C),fun C => (openV C).inter (opened _),
    iUnion_eq_univ_iff.mpr ?_,few.subset (fun _ => inter_subset_left),fun C => ⟨index C,inter_subset_right⟩⟩
  intro x
  obtain ⟨i,hit⟩ := cover x
  obtain ⟨z,belongs⟩ := iUnion_eq_univ_iff.mp (full i) ⟨x,hit⟩
  let C : cells := ⟨Subtype.val '' F i z,mem_iUnion.mpr ⟨i,mem_range_self _⟩⟩
  have member : x ∈ C.val := ⟨⟨x,hit⟩,belongs,rfl⟩
  exact ⟨C,contains C member,small C member⟩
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

theorem pseudoMetricOfShrinkingClosedCovers [RegularSpace X] (collection : ℕ → Set (Set X))
    (localized : ∀ n, LocallyFinite (Subtype.val : collection n → Set X))
    (sealed : ∀ n, ∀ U : collection n, IsClosed U.val)
    (covers : ∀ n, ∀ x : X, ∃ U : collection n, x ∈ U.val)
    (enlarge : ∀ n, ∃ V : collection n → Set X, (∀ U, IsOpen (V U)) ∧ LocallyFinite V ∧
      ∀ U, U.val ⊆ V U)
    (shrinks : ∀ x : X, ∀ N : Set X, x ∈ N → IsOpen N →
      ∃ n, ∀ U : collection n, x ∈ U.val → U.val ⊆ N) : PseudoMetrizableSpace X := by
  choose V opened few contains using enlarge
  choose layers localLayers opens star using fun n =>
    patternLayer (localized n) (sealed n) (V n) (opened n) (few n) (contains n)
  refine theorem_10_3_1.mpr ⟨inferInstance,⋃ n, layers n,
    isTopologicalBasis_of_isOpen_of_nhds ?_ ?_,layers,rfl,localLayers⟩
  · intro W member
    obtain ⟨n,hit⟩ := mem_iUnion.mp member
    exact opens n W hit
  · intro x N hit openN
    obtain ⟨n,small⟩ := shrinks x N hit openN
    obtain ⟨W,basic,around,controls⟩ := star n x
    refine ⟨W,mem_iUnion.mpr ⟨n,basic⟩,around,fun y nearby => ?_⟩
    obtain ⟨U,member⟩ := covers n y
    exact small U (controls y nearby U member) member

theorem pseudoMetricOfLocallyFiniteClosedCover (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ∀ x, ∃ i, x ∈ pieces i) (sparse : LocallyFinite pieces)
    (compatible : ∀ i, PseudoMetrizableSpace (pieces i)) :
    PseudoMetrizableSpace X := by
  classical
  haveI := compatible
  letI : ∀ i, PseudoMetricSpace (pieces i) := fun i => pseudoMetrizableSpacePseudoMetric _
  haveI : RegularSpace X := regularSpaceOfLocallyFiniteClosedCover pieces closed cover sparse
    (fun _ => inferInstance)
  choose F closedF covers finite small using fun (n : ℕ) i =>
    problem_10_2_125 (X := pieces i) ⟨inferInstance,inferInstance⟩
      (fun x => ball x (reciprocal n)) (fun _ => isOpen_ball)
      (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_ball_self (reciprocalPositive n)⟩)
  let blocks := fun n i => range fun z => Subtype.val '' F n i z
  let collection := fun n => ⋃ i, blocks n i
  have localized (n) : LocallyFinite (Subtype.val : collection n → Set X) := by
    apply locallyFiniteBlocks pieces sparse (blocks := blocks n)
      (fun i => (problem_10_2_10 (closed i) (finite n i)).on_range)
    rintro i _ ⟨z,rfl⟩ _ ⟨y,_,rfl⟩
    exact y.property
  have sealed (n) (U : collection n) : IsClosed U.val := by
    obtain ⟨i,z,eq⟩ := mem_iUnion.mp U.property
    rw [← eq]
    exact (closed i).isClosedMap_subtype_val _ (closedF n i z)
  refine pseudoMetricOfShrinkingClosedCovers collection localized sealed ?_
    (fun n => enlargeUnion pieces closed cover sparse
      (fun _ => inferInstance) (localized n) (sealed n)) ?_
  · intro n y
    obtain ⟨i,member⟩ := cover y
    obtain ⟨z,belongs⟩ := iUnion_eq_univ_iff.mp (covers n i) ⟨y,member⟩
    exact ⟨⟨_,mem_iUnion.mpr ⟨i,mem_range_self z⟩⟩,⟨y,member⟩,belongs,rfl⟩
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
    -- Only pieces through x can supply a cell containing x.
    have together : ∀ᶠ n : ℕ in atTop, ∀ i ∈ {i | x ∈ pieces i}, ∀ z,
        x ∈ Subtype.val '' F n i z → Subtype.val '' F n i z ⊆ N :=
      (eventually_all_finite (sparse.point_finite x)).mpr fun i _ => eventual i
    obtain ⟨n,smallAtPoint⟩ := together.exists
    refine ⟨n,?_⟩
    rintro ⟨U,member⟩
    obtain ⟨i,z,rfl⟩ := mem_iUnion.mp member
    intro incident
    have atX : x ∈ pieces i := by
      obtain ⟨point,_,same⟩ := incident
      exact same ▸ point.property
    exact smallAtPoint i atX z incident

theorem problem_10_3_202 [Finite ι] (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ∀ x, ∃ i, x ∈ pieces i) (compatible : ∀ i, PseudoMetrizableSpace (pieces i)) :
    PseudoMetrizableSpace X :=
  pseudoMetricOfLocallyFiniteClosedCover pieces closed cover (example_10_2_4_finite _) compatible
abbrev FiniteClosedUnionPseudometrizable := @problem_10_3_202

end Wilansky.TopologyForAnalysis.Chapter10
