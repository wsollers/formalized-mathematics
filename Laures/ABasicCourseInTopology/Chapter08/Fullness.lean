import Laures.ABasicCourseInTopology.Chapter08.Transport
import Laures.ABasicCourseInTopology.Chapter06.Local

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology CategoryTheory Chapter06
universe u v
variable {B : Type u} [TopologicalSpace B] {P Q : Cover.{u,v} B}

theorem remark_8_4_1 (B : Type u) [TopologicalSpace B] : (Monodromy.{u,v} B).Faithful where
  map_injective {P Q} {f g} equalTransformations := Subtype.ext (ContinuousMap.ext fun x =>
    congrArg (fun transformation : CoveringTransportFunctor P.covering ⟶ CoveringTransportFunctor Q.covering =>
      (transformation.app ⟨P.p x⟩ (⟨x,rfl⟩ : Fiber P.p (P.p x))).val) equalTransformations)
abbrev FaithfulTransport := remark_8_4_1

def p177_l17 (P : Cover B) : P.total ≃ Σ b, Fiber P.p b :=
  ⟨fun x => ⟨P.p x,x,rfl⟩,fun z => z.2.val,fun _ => rfl,by
    rintro ⟨b,x,overBase⟩
    change P.p x = b at overBase
    subst b
    rfl⟩
abbrev TotalSetAsSum := @p177_l17

def p177_l23 (transformation : CoveringTransportFunctor P.covering ⟶ CoveringTransportFunctor Q.covering)
    (x : P.total) :=
  (transformation.app ⟨P.p x⟩ (⟨x,rfl⟩ : Fiber P.p (P.p x))).val
abbrev RealizeMap := @p177_l23

lemma realizedMapOverBase (transformation : CoveringTransportFunctor P.covering ⟶ CoveringTransportFunctor Q.covering)
    (x : P.total) :
    Q.p (p177_l23 transformation x) = P.p x :=
  (transformation.app ⟨P.p x⟩ (⟨x,rfl⟩ : Fiber P.p (P.p x))).property

lemma realizedMapOnFiber (transformation : CoveringTransportFunctor P.covering ⟶ CoveringTransportFunctor Q.covering)
    {b : B} (x : Fiber P.p b) :
    onFiber (P := P) (Q := Q) (p177_l23 transformation) (realizedMapOverBase transformation) b x = transformation.app ⟨b⟩ x := by
  rcases x with ⟨x,overBase⟩
  change P.p x = b at overBase
  subst b
  exact Subtype.ext rfl

theorem p177_l30 {X : Type*} [TopologicalSpace X] {p : X → B} (coveringMap : Covering p)
    [LocallyPathConnectedSpace B] : LocallyPathConnectedSpace X := by
  apply p118_l12.mpr
  intro x W neighborhood
  obtain ⟨V,chartNeighborhood,chartEmbedding⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp coveringMap.isLocalHomeomorph x
  letI : LocallyPathConnectedSpace V := chartEmbedding.locallyPathConnectedSpace
  obtain ⟨A,smallerNeighborhood,pathConnected,contained⟩ := p118_l12.mp ‹LocallyPathConnectedSpace V›
    ⟨x,mem_of_mem_nhds chartNeighborhood⟩ _ (continuous_subtype_val.continuousAt.preimage_mem_nhds neighborhood)
  have imageNeighborhood := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin smallerNeighborhood
  rw [Subtype.range_val,nhdsWithin_eq_nhds.mpr chartNeighborhood] at imageNeighborhood
  exact ⟨_,imageNeighborhood,pathConnected.image continuous_subtype_val,image_subset_iff.mpr contained⟩
abbrev LocalPathsUpstairs := @p177_l30

theorem p177_l31 {X : Type*} [TopologicalSpace X] {p : X → B} (coveringMap : Covering p)
    (surjective : Function.Surjective p) [LocallyPathConnectedSpace X] : LocallyPathConnectedSpace B :=
  (coveringMap.isQuotientMap surjective).locallyPathConnectedSpace
abbrev LocalPathsDownstairs := @p177_l31

theorem p183_l14_counterexample :
    PathConnectedSpace Unit ∧ LocallyPathConnectedSpace Unit ∧
    Covering (Sum.inl : Unit → Unit ⊕ ↥Comb) ∧
    ¬ LocallyPathConnectedSpace (Unit ⊕ ↥Comb) := by
  have localUnit : LocallyPathConnectedSpace Unit := by
    apply p118_l12.mpr
    intro x U near
    exact ⟨{x},(isOpen_discrete _).mem_nhds rfl,isPathConnected_singleton x,
      singleton_subset_iff.mpr (mem_of_mem_nhds near)⟩
  refine ⟨⟨⟨()⟩,fun x y => by cases x; cases y; exact Joined.refl _⟩,
    localUnit,?_,fun localPaths => ?_⟩
  · let p : Unit → Unit ⊕ ↥Comb := Sum.inl
    intro b
    by_cases hit : b ∈ range p
    · have over (u : range p) : p () = u.val := by
        obtain ⟨⟨⟩,eq⟩ := u.property
        exact eq
      let sheet : Sheets p (range p) Unit :=
        ⟨fun _ _ => (),fun _ => continuous_const,fun _ _ _ => isOpen_discrete _,
          fun _ => over,fun _ _ _ => ⟨(),Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩⟩
      exact sheet.even isOpen_range_inl continuous_inl hit
    letI : IsEmpty (Fiber p b) :=
      ⟨fun x => hit ⟨x.val,x.property⟩⟩
    exact IsEvenlyCovered.of_preimage_eq_empty (Fiber p b)
      (isClosed_range_inl.isOpen_compl.mem_nhds hit)
      (eq_empty_of_forall_notMem fun x outside => outside (mem_range_self x))
  · exact p118_l16_notlocal
      (show IsOpenEmbedding (Sum.inr : ↥Comb → Unit ⊕ ↥Comb) from
        IsOpenEmbedding.inr).locallyPathConnectedSpace
abbrev OneSheetCanMissTheComb := p183_l14_counterexample

variable [LocallyPathConnectedSpace B]

theorem theorem_8_4_2 (f : P.total → Q.total) (overBase : ∀ x, Q.p (f x) = P.p x) :
    Continuous f ↔ ∀ {b c : B} (a : Path.Homotopic.Quotient b c) (x : Fiber P.p b),
      Q.covering.monodromy a (onFiber (P := P) (Q := Q) f overBase b x) =
        onFiber (P := P) (Q := Q) f overBase c (P.covering.monodromy a x) := by
  refine ⟨fun continuousMap _ _ a x => p175_l14 (P := P) (Q := Q) ⟨⟨f,continuousMap⟩,overBase⟩ a x,fun commutesWithTransport => ?_⟩
  letI := p177_l30 P.covering
  rw [continuous_iff_continuousAt]
  intro x
  let localHomeomorphism := Q.covering.isLocalHomeomorph
  let inverseBranch := localHomeomorphism.localInverseAt (f x)
  have inChart : P.p x ∈ inverseBranch.source := (overBase x) ▸ localHomeomorphism.apply_self_mem_localInverseAt_source
  obtain ⟨U,neighborhood,pathConnected,contained⟩ := p118_l12.mp ‹LocallyPathConnectedSpace P.total› x _
    ((inverseBranch.open_source.preimage P.covering.continuous).mem_nhds inChart)
  apply ((inverseBranch.continuousAt inChart).comp P.covering.continuous.continuousAt).congr
  filter_upwards [neighborhood] with y nearby
  obtain ⟨joiningPath,pathStaysInside⟩ := pathConnected.joinedIn _ (mem_of_mem_nhds neighborhood) y nearby
  let projectedPath := joiningPath.map P.covering.continuous
  let liftThroughBranch : Path (f x) (inverseBranch (P.p y)) := {
    toFun := inverseBranch ∘ projectedPath
    continuous_toFun := inverseBranch.continuousOn.comp_continuous projectedPath.continuous
      (fun time => contained (pathStaysInside time))
    source' := by
      rw [Function.comp_apply,projectedPath.source,← overBase]
      exact localHomeomorphism.localInverseAt_apply_self
    target' := by rw [Function.comp_apply,projectedPath.target] }
  let branchEndpoint : Fiber Q.p (P.p y) :=
    ⟨inverseBranch (P.p y),localHomeomorphism.apply_localInverseAt_of_mem (contained nearby)⟩
  have naturality := commutesWithTransport (.mk projectedPath) ⟨x,rfl⟩
  rw [show P.covering.monodromy (.mk projectedPath) ⟨x,rfl⟩ = ⟨y,rfl⟩ from
    P.covering.monodromy_map (.mk joiningPath)] at naturality
  have transportEndpoint : Q.covering.monodromy (.mk projectedPath)
      (onFiber (P := P) (Q := Q) f overBase _ ⟨x,rfl⟩) = branchEndpoint := by
    apply Q.covering.monodromy_eq_of_map_eq (.mk liftThroughBranch)
    rw [← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    ext time; exact localHomeomorphism.apply_localInverseAt_of_mem (contained (pathStaysInside time))
  exact congrArg Subtype.val (transportEndpoint.symm.trans naturality)
abbrev ContinuousExactlyNatural := @theorem_8_4_2

theorem corollary_8_4_3 (B : Type u) [TopologicalSpace B] [LocallyPathConnectedSpace B] :
    Chapter07.FullyFaithful (Monodromy.{u,v} B) := by
  letI := remark_8_4_1.{u,v} B
  intro P Q
  refine ⟨(Monodromy B).map_injective,fun transformation => ?_⟩
  have continuousRealization : Continuous (p177_l23 (P := P) (Q := Q) transformation) := by
    apply (theorem_8_4_2 (P := P) (Q := Q) _ (realizedMapOverBase transformation)).mpr
    intro b c a x
    rw [realizedMapOnFiber,realizedMapOnFiber]
    exact (ConcreteCategory.congr_hom (transformation.naturality (X := ⟨b⟩) (Y := ⟨c⟩) a) x).symm
  refine ⟨⟨⟨_,continuousRealization⟩,realizedMapOverBase transformation⟩,?_⟩
  refine NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact realizedMapOnFiber transformation x
abbrev FullyFaithfulTransport := corollary_8_4_3

theorem p178_l28 (P Q : Cover.{u,v} B) :
    Nonempty (P ≅ Q) ↔ Nonempty (CoveringTransportFunctor P.covering ≅ CoveringTransportFunctor Q.covering) := by
  letI := remark_8_4_1.{u,v} B
  letI : (Monodromy.{u,v} B).Full := ⟨fun {P Q} => (corollary_8_4_3 B P Q).2⟩
  exact ⟨Nonempty.map (Monodromy B).mapIso,Nonempty.map (Monodromy B).preimageIso⟩
abbrev TransportDetectsIso := @p178_l28
end Laures.ABasicCourseInTopology.Chapter08
