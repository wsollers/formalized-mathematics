import Wilansky.TopologyForAnalysis.Chapter06.ProductExamples
import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Group.Quotient

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Topology TopologicalSpace Set Filter Function
variable {X Y Z I D : Type*} [source : TopologicalSpace X] [target : TopologicalSpace Y]
  [TopologicalSpace Z] {f : X → Y}

abbrev definition_6_5_1 (f : X → Y) (_onto : Surjective f) := coinduced f source
abbrev QuotientTopology := @definition_6_5_1
theorem p122_l44 (onto : Surjective f) :
    IsLeast {t | Continuous[source,t] f} (QuotientTopology f onto) :=
  ⟨continuous_coinduced_rng,fun _ continuity => continuous_iff_coinduced_le.mp continuity⟩
abbrev FinestTargetForContinuity := @p122_l44
abbrev p123_l10 (f : X → Y) := IsQuotientMap f
abbrev QuotientMap := @p123_l10
theorem p123_l14 (onto : Surjective f) : @IsQuotientMap X Y source (QuotientTopology f onto) f := by
  letI := QuotientTopology f onto
  exact ⟨⟨rfl⟩,onto⟩
abbrev RetopologizeTarget := @p123_l14

theorem theorem_6_5_1 (continuous : Continuous f) (opened : IsOpenMap f)
    (onto : Surjective f) : IsQuotientMap f := opened.isQuotientMap continuous onto
abbrev OpenSurjectionQuotient := @theorem_6_5_1
theorem p123_l23 {A : I → Type*} [∀ i, TopologicalSpace (A i)]
    [∀ i, Nonempty (A i)] (i : I) : IsQuotientMap (eval i : (∀ i, A i) → A i) :=
  theorem_6_5_1 (continuous_apply _) (isOpenMap_eval i) (p117_l13 i)
abbrev ProjectionQuotient := @p123_l23
theorem theorem_6_5_2 (continuous : Continuous f) (closed : IsClosedMap f)
    (onto : Surjective f) : IsQuotientMap f := closed.isQuotientMap continuous onto
abbrev ClosedSurjectionQuotient := @theorem_6_5_2
theorem theorem_6_5_3 [CompactSpace X] [T2Space Y] (continuous : Continuous f)
    (onto : Surjective f) : IsQuotientMap f :=
  theorem_6_5_2 continuous (fun _ closed => (closed.isCompact.image continuous).isClosed) onto
abbrev CompactToHausdorffQuotient := @theorem_6_5_3
theorem theorem_6_5_4 (quotient : IsQuotientMap f) (g : Y → Z) :
    Continuous g ↔ Continuous (g ∘ f) := quotient.continuous_iff
abbrev ContinuityFromQuotient := @theorem_6_5_4

abbrev p124_l26 (relation : Setoid X) (x : X) := {y | relation.r y x}
abbrev EquivalenceClass := @p124_l26
abbrev p124_l42 (relation : Setoid X) := Quotient relation
abbrev ClassSpace := @p124_l42
abbrev p124_l44 (relation : Setoid X) := Quotient.mk relation
abbrev ClassProjection := @p124_l44
theorem p124_l41 (relation : Setoid X) (x y : X) :
    y ∈ EquivalenceClass relation x ↔ ClassProjection relation y = ClassProjection relation x :=
  ⟨Quotient.sound,Quotient.exact⟩
abbrev ClassMembershipByProjection := @p124_l41
theorem example_6_5_3 {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    {y | y * x⁻¹ ∈ H} = (· * x) '' (H : Set G) := by
  ext y
  constructor
  · intro member; exact ⟨y * x⁻¹,member,inv_mul_cancel_right _ _⟩
  rintro ⟨s,member,rfl⟩
  simpa using member
abbrev RightCosetAsClass := @example_6_5_3
theorem p124_l48 {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    Nonempty (Group (G ⧸ H)) := ⟨inferInstance⟩
abbrev NormalSubgroupQuotientGroup := @p124_l48
abbrev example_6_5_4 (f : X → Y) := Setoid.ker f
abbrev FiberRelation := @example_6_5_4
def p124_l54 (onto : Surjective f) : ClassSpace (FiberRelation f) ≃ Y :=
  Setoid.quotientKerEquivOfSurjective f onto
abbrev FiberClassEquivalence := @p124_l54
theorem p124_l58 (onto : Surjective f) :
    (p124_l54 onto) ∘ ClassProjection (FiberRelation f) = f := rfl
abbrev FiberFactorization := @p124_l58

def partitionRelation (blocks : Set (Set X)) (partition : ∀ x, ∃! S ∈ blocks, x ∈ S) :
    Setoid X := Setoid.ker fun x => (partition x).choose
theorem example_6_5_5 (blocks : Set (Set X)) (partition : ∀ x, ∃! S ∈ blocks, x ∈ S)
    (inhabited : ∀ S ∈ blocks, S.Nonempty) :
    range (EquivalenceClass (partitionRelation blocks partition)) = blocks := by
  have classes (x : X) : EquivalenceClass (partitionRelation blocks partition) x =
      (partition x).choose := by
    ext y
    change (partition y).choose = (partition x).choose ↔ y ∈ (partition x).choose
    constructor
    · intro same
      rw [← same]
      exact (partition y).choose_spec.1.2
    intro member
    exact (partition y).unique (partition y).choose_spec.1 ⟨(partition x).choose_spec.1.1,member⟩
  ext S
  constructor
  · rintro ⟨x,rfl⟩; rw [classes]; exact (partition x).choose_spec.1.1
  intro block
  obtain ⟨x,member⟩ := inhabited S block
  exact ⟨x,(classes x).trans ((partition x).unique (partition x).choose_spec.1 ⟨block,member⟩)⟩
abbrev PartitionClassRecovery := @example_6_5_5
theorem p125_l13 (relation : Setoid X) : IsQuotientMap (ClassProjection relation) :=
  isQuotientMap_quotient_mk'
abbrev CanonicalIdentification := @p125_l13
def theorem_6_5_5 (onto : Surjective f) :
    @Homeomorph (ClassSpace (FiberRelation f)) Y inferInstance (QuotientTopology f onto) := by
  letI := QuotientTopology f onto
  have quotient : IsQuotientMap f := p123_l14 onto
  exact IsQuotientMap.homeomorph (f := (⟨f,quotient.continuous⟩ : ContinuousMap X Y)) quotient
abbrev QuotientByFibers := @theorem_6_5_5
theorem p126_l29 (relation : Setoid X) {net : D → X} {L : Filter D} {x : X}
    (limit : Tendsto net L (𝓝 x)) :
    Tendsto (ClassProjection relation ∘ net) L (𝓝 (ClassProjection relation x)) :=
  ((p125_l13 relation).continuous.tendsto x).comp limit
abbrev IdentificationPreservesLimits := @p126_l29

theorem problem_6_5_4 (quotient : IsQuotientMap f) (S : Set Y) :
    IsClosed S ↔ IsClosed (f ⁻¹' S) := quotient.isCoinducing.isClosed_preimage.symm
abbrev QuotientClosedSetCriterion := @problem_6_5_4
theorem problem_6_5_5 (quotient : IsQuotientMap f) (injective : Injective f) :
    IsHomeomorph f := isHomeomorph_iff_isQuotientMap_injective.mpr ⟨quotient,injective⟩
abbrev InjectiveQuotientHomeomorphism := @problem_6_5_5
theorem problem_6_5_7_a : IsQuotientMap (Prod.fst : ℝ × ℝ → ℝ) ∧
    IsOpenMap (Prod.fst : ℝ × ℝ → ℝ) ∧ ¬ IsClosedMap (Prod.fst : ℝ × ℝ → ℝ) :=
  ⟨theorem_6_5_1 continuous_fst isOpenMap_fst (fun x => ⟨(x,0),rfl⟩),isOpenMap_fst,problem_6_4_4⟩
abbrev OpenNonclosedQuotient := problem_6_5_7_a
theorem problem_6_5_10 {g : Y → X} (projection : Continuous f) (sectionMap : Continuous g)
    (splits : RightInverse g f) : IsQuotientMap f :=
  IsQuotientMap.of_inverse sectionMap projection splits
abbrev SplitSurjectionQuotient := @problem_6_5_10
theorem problem_6_5_11 {S : Set X} {r : X → S} (retract : Chapter04.Retraction r) :
    IsQuotientMap r := problem_6_5_10 retract.1 continuous_subtype_val retract.2
abbrev RetractionsQuotient := @problem_6_5_11
theorem problem_6_5_105_a (X : Type*) [TopologicalSpace X] :
    TotallyDisconnectedSpace (ConnectedComponents X) := inferInstance
abbrev ComponentsTotallyDisconnected := problem_6_5_105_a
theorem problem_6_5_106 (onto : Surjective f)
    (universal : ∀ (t : TopologicalSpace Y), Continuous[target,t] (id : Y → Y) ↔
      Continuous[source,t] f) : IsQuotientMap f := by
  have one := (universal target).mp continuous_id
  have two := (universal (coinduced f source)).mpr continuous_coinduced_rng
  exact ⟨⟨le_antisymm (continuous_id_iff_le.mp two)
    (continuous_iff_coinduced_le.mp one)⟩,onto⟩
abbrev QuotientDeterminedByContinuityTests := @problem_6_5_106
theorem problem_6_5_108 (t u : TopologicalSpace X) :
    coinduced (Sum.elim id id : X ⊕ X → X) (@instTopologicalSpaceSum X X t u) = t ⊔ u :=
  TopologicalSpace.ext_iff.mpr fun _ => Iff.rfl
abbrev FoldSumGivesCommonOpens := @problem_6_5_108
theorem problem_6_5_109_b [LocallyConnectedSpace X] (quotient : IsQuotientMap f) :
    LocallyConnectedSpace Y := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U opened y member
  apply quotient.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x component
  have belongs : x ∈ f ⁻¹' U := connectedComponentIn_subset U y component
  have inside := quotient.continuous.image_connectedComponentIn_subset belongs
  rw [image_preimage_eq _ quotient.surjective,← connectedComponentIn_eq component] at inside
  exact mem_of_superset (connectedComponentIn_mem_nhds
    ((opened.preimage quotient.continuous).mem_nhds belongs)) (image_subset_iff.mp inside)
abbrev LocalConnectednessDescends := @problem_6_5_109_b
theorem problem_6_5_110 (quotient : IsQuotientMap f)
    (fibers : ∀ y, IsPreconnected (f ⁻¹' {y})) {S : Set Y} (closed : IsClosed S) :
    IsPreconnected S ↔ IsPreconnected (f ⁻¹' S) := by
  constructor
  · intro connected
    rcases S.eq_empty_or_nonempty with rfl | inhabited
    · simpa using (isPreconnected_empty : IsPreconnected (∅ : Set X))
    exact (quotient.isCoinducing.isConnected_preimage_of_isClosed
      (fun y => ⟨quotient.surjective y,fibers y⟩) closed ⟨inhabited,connected⟩).2
  intro connected
  simpa only [image_preimage_eq _ quotient.surjective] using
    connected.image f quotient.continuous.continuousOn
abbrev ClosedConnectedSetsLift := @problem_6_5_110
theorem problem_6_5_111 (quotient : IsQuotientMap f)
    (fibers : ∀ y, IsPreconnected (f ⁻¹' {y})) {S : Set Y} (opened : IsOpen S) :
    IsPreconnected S ↔ IsPreconnected (f ⁻¹' S) := by
  refine ⟨fun connected => ?_,fun connected => ?_⟩
  · intro U V openU openV cover hitU hitV
    by_contra noHit
    have saturated (A : Set X) (B : Set X) (first : IsOpen A) (second : IsOpen B)
        (covers : f ⁻¹' S ⊆ A ∪ B) (apart : ¬ ((f ⁻¹' S) ∩ (A ∩ B)).Nonempty) :
        f ⁻¹' (f '' (f ⁻¹' S ∩ A)) = f ⁻¹' S ∩ A := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro x ⟨z,⟨member,inside⟩,same⟩
      have included : f ⁻¹' {f x} ⊆ f ⁻¹' S :=
        preimage_mono (singleton_subset_iff.mpr (same ▸ (show f z ∈ S from member)))
      refine ⟨included rfl,?_⟩
      by_contra outside
      obtain ⟨w,inFiber,both⟩ := fibers (f x) A B first second (included.trans covers)
        ⟨z,same,inside⟩ ⟨x,rfl,(covers (included rfl)).resolve_left outside⟩
      exact apart ⟨w,included inFiber,both⟩
    have left := saturated U V openU openV cover noHit
    have right := saturated V U openV openU (by rwa [union_comm]) (by rwa [inter_comm V U])
    have imageOpen : IsOpen (f '' (f ⁻¹' S ∩ U)) := quotient.isOpen_preimage.mp
      (left.symm ▸ ((opened.preimage quotient.continuous).inter openU))
    have imageOpen' : IsOpen (f '' (f ⁻¹' S ∩ V)) := quotient.isOpen_preimage.mp
      (right.symm ▸ ((opened.preimage quotient.continuous).inter openV))
    obtain ⟨x,hx⟩ := hitU
    obtain ⟨z,hz⟩ := hitV
    have imageCover : S ⊆ f '' (f ⁻¹' S ∩ U) ∪ f '' (f ⁻¹' S ∩ V) := by
      intro y member
      obtain ⟨a,rfl⟩ := quotient.surjective y
      exact (cover member).imp (fun h => ⟨a,⟨member,h⟩,rfl⟩) (fun h => ⟨a,⟨member,h⟩,rfl⟩)
    obtain ⟨y,member,inLeft,inRight⟩ := connected _ _ imageOpen imageOpen' imageCover
      ⟨f x,hx.1,x,hx,rfl⟩ ⟨f z,hz.1,z,hz,rfl⟩
    obtain ⟨a,rfl⟩ := quotient.surjective y
    exact noHit ⟨a,member,(show a ∈ f ⁻¹' S ∩ U by rw [← left]; exact inLeft).2,
      (show a ∈ f ⁻¹' S ∩ V by rw [← right]; exact inRight).2⟩
  simpa only [image_preimage_eq _ quotient.surjective] using
    connected.image f quotient.continuous.continuousOn
abbrev OpenConnectedSetsLift := @problem_6_5_111
theorem problem_6_5_112 (onto : Surjective f) : @IsQuotientMap X Y (WeakBy f) target f :=
  @IsInducing.isQuotientMap_of_surjective X Y (WeakBy f) target f (IsInducing.induced f) onto
abbrev SingleWeakSurjectionQuotient := @problem_6_5_112

private theorem boolTopologiesDiffer : (⊥ : TopologicalSpace Bool) ≠ ⊤ := by
  intro same
  apply problem_6_4_107
  rw [← same]
  exact ⟨@Homeomorph.refl Bool ⊥⟩

theorem problem_6_5_113 : ∃ t u : TopologicalSpace Bool, t ≠ u ∧
    @IsQuotientMap Bool Unit t inferInstance (fun _ => ()) ∧
    @IsQuotientMap Bool Unit u inferInstance (fun _ => ()) := by
  have each (t : TopologicalSpace Bool) :
      @IsQuotientMap Bool Unit t inferInstance (fun _ => ()) := by
    letI := t
    exact problem_6_5_10 continuous_const (g := fun _ => true) continuous_const
      (fun _ => Subsingleton.elim _ _)
  exact ⟨⊥,⊤,boolTopologiesDiffer,each _,each _⟩
abbrev DifferentSourcesSameQuotient := problem_6_5_113
theorem problem_6_5_114 :
    ∃ t u : TopologicalSpace Bool, ¬ @IsQuotientMap Bool Bool
      (induced id t ⊓ induced id u) u id := by
  refine ⟨⊥,⊤,fun quotient => ?_⟩
  obtain ⟨⟨same⟩,_⟩ := quotient
  rw [@induced_id Bool ⊥,@induced_id Bool ⊤,inf_of_le_left le_top,@coinduced_id Bool ⊥] at same
  exact boolTopologiesDiffer same.symm
abbrev SecondWeakTestNeedNotBeQuotient := problem_6_5_114

end Wilansky.TopologyForAnalysis.Chapter06
