import Laures.ABasicCourseInTopology.Chapter08.Classification
import Laures.ABasicCourseInTopology.Chapter05.Weyl
import Mathlib.CategoryTheory.InducedCategory

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Chapter05
universe u
variable {G : Type u} [Group G]

def cosets (H : Subgroup G) : Actions G where
  obj _ := G ⧸ H
  map g := ↾(fun q => (g : G) • q)
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => one_smul G x
  map_comp g k := ConcreteCategory.hom_ext _ _ fun x => mul_smul (k : G) g x

abbrev definition_8_5_2 (G : Type u) [Group G] :=
  InducedCategory (Actions G) (cosets (G := G))
abbrev OrbitCategory := definition_8_5_2

def p182_l31 (H : Subgroup G) : Weyl H ≃* Aut (cosets H) := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  let translation (w : Weyl H) : cosets H ⟶ cosets H :=
    SingleObj.natTrans (F := cosets H) (G := cosets H) (↾fun q => translate H q w)
      (fun g => ConcreteCategory.hom_ext _ _ fun q => (p103_l06 H w).2 g q)
  have composeTranslations (v w : Weyl H) : translation v ≫ translation w = translation (v*w) := by
    refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun q => ?_)
    exact (p103_l04 H).1.2.2 q v w
  have translateIdentity : translation 1 = 𝟙 _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => (p103_l04 H).1.2.1 q)
  let inverseTranslation (w : Weyl H) : Aut (cosets H) :=
    ⟨translation w⁻¹,translation w,by rw [composeTranslations,inv_mul_cancel,translateIdentity],by rw [composeTranslations,mul_inv_cancel,translateIdentity]⟩
  apply MulEquiv.ofBijective (⟨⟨inverseTranslation,Iso.ext (by
    change translation (1 : Weyl H)⁻¹ = 𝟙 (cosets H)
    rw [inv_one,translateIdentity])⟩,
    fun v w => Iso.ext (show translation (v*w)⁻¹ = translation w⁻¹ ≫ translation v⁻¹ by rw [composeTranslations,mul_inv_rev])⟩ :
      Weyl H →* Aut (cosets H))
  constructor
  · intro v w e
    obtain ⟨m,firstRepresentative⟩ := QuotientGroup.mk_surjective v⁻¹
    obtain ⟨n,representative⟩ := QuotientGroup.mk_surjective w⁻¹
    have cosetEquation : translate H (coset H 1) v⁻¹ = translate H (coset H 1) w⁻¹ :=
      congrArg (fun k : Aut (cosets H) => k.hom.app (SingleObj.star G) (coset H 1)) e
    rw [← firstRepresentative,← representative,(p103_l04 H).2,(p103_l04 H).2,one_mul,one_mul,QuotientGroup.eq] at cosetEquation
    have sameClass : wclass H m = wclass H n := by
      apply QuotientGroup.eq.mpr
      exact cosetEquation
    exact inv_injective (firstRepresentative.symm.trans (sameClass.trans representative))
  intro k
  let cosetMap (q : G ⧸ H) : G ⧸ H := k.hom.app (SingleObj.star G) q
  have equivariant (g : G) (q : G ⧸ H) : cosetMap (g • q) = g • cosetMap q :=
    ConcreteCategory.congr_hom (k.hom.naturality (X := SingleObj.star G)
      (Y := SingleObj.star G) g) q
  obtain ⟨n,cosetEquation,_,representative⟩ := p103_l07 H cosetMap equivariant
  let m : NormalizingSubgroup H := ⟨n,representative (k.app (SingleObj.star G)).toEquiv.injective⟩
  refine ⟨(wclass H m)⁻¹,Iso.ext ?_⟩
  change translation ((wclass H m)⁻¹)⁻¹ = k.hom
  rw [inv_inv]
  refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun q => ?_)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  exact (cosetEquation g).symm
abbrev WeylActsByInverseTranslation := @p182_l31

variable {B : Type u} [TopologicalSpace B] [ConnectedSpace B] [LocallyPathConnectedSpace B]

def p181_l29 (P : Cover.{u,u} B) [ConnectedSpace P.total] {b : B} (x : Fiber P.p b) :
    cosets (imageAt P.covering x) ≅ (fiberAt b).obj P := by
  letI := p177_l30 P.covering
  letI : PathConnectedSpace P.total := .of_locallyPathConnectedSpace
  letI := P.covering.fundamentalGroupMulAction b
  have equivariantBijection : ∃ f : (FundamentalGroup B b ⧸ imageAt P.covering x) ≃ Fiber P.p b,
      ∀ (g : FundamentalGroup B b) q, f (g • q) = g • f q := by
    rw [theorem_8_3_5_stabilizer]
    refine ⟨Equiv.ofBijective (MulAction.ofQuotientStabilizer _ x)
      ⟨MulAction.injective_ofQuotientStabilizer _ x,fun y => ?_⟩,
      MulAction.ofQuotientStabilizer_smul _ x⟩
    obtain ⟨g,transportsToTarget⟩ := ((p181_l28 P b).mp inferInstance).2 x y
    exact ⟨QuotientGroup.mk g,transportsToTarget⟩
  let f := equivariantBijection.choose
  exact NatIso.ofComponents (fun _ => f.toIso)
    (fun {_ _} g => ConcreteCategory.hom_ext _ _ fun q => equivariantBijection.choose_spec g q)
abbrev FiberAsHomogeneousSpace := @p181_l29

def corollary_8_5_5 (P : Cover.{u,u} B) [ConnectedSpace P.total] {b : B}
    (x : Fiber P.p b) : Deck P.p ≃* Weyl (imageAt P.covering x) := by
  letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
  letI := p181_l10 b
  letI := remark_8_4_1.{u,u} B
  letI : (Monodromy.{u,u} B).Full := ⟨fun {P Q} => (corollary_8_4_3 B P Q).2⟩
  let fullyFaithful := Functor.FullyFaithful.ofFullyFaithful (fiberAt b)
  exact (p167_l16 P).symm.trans ((fullyFaithful.autMulEquivOfFullyFaithful P).trans
    ((Aut.autMulEquivOfIso (p181_l29 P x).symm).trans (p182_l31 _).symm))
abbrev DeckAsWeylGroup := @corollary_8_5_5

abbrev ConnectedCoverObject (B : Type u) [TopologicalSpace B] :=
  {P : Cover.{u,u} B // ConnectedSpace P.total}
abbrev ConnectedCovers (B : Type u) [TopologicalSpace B] :=
  InducedCategory (Cover.{u,u} B) (fun P : ConnectedCoverObject B => P.val)

def fromCosets (b : B) [(fiberAt b).IsEquivalence] (H : Subgroup (FundamentalGroup B b)) :
    ConnectedCoverObject B := by
  let P := (fiberAt b).objPreimage (cosets H)
  let cosetIso := ((fiberAt b).objObjPreimageIso (cosets H)).symm
  let identifyFiber := (cosetIso.app (SingleObj.star _)).toEquiv
  refine ⟨P,(p181_l28 P b).mpr ⟨⟨identifyFiber (QuotientGroup.mk 1)⟩,fun x y => ?_⟩⟩
  obtain ⟨u,rfl⟩ := identifyFiber.surjective x
  obtain ⟨v,rfl⟩ := identifyFiber.surjective y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨c,rfl⟩ := QuotientGroup.mk_surjective v
  refine ⟨c*a⁻¹,?_⟩
  have naturality := ConcreteCategory.congr_hom (cosetIso.hom.naturality (X := SingleObj.star _)
    (Y := SingleObj.star _) (c*a⁻¹)) (QuotientGroup.mk a)
  exact naturality.symm.trans (congrArg (fun g => identifyFiber (QuotientGroup.mk g)) (inv_mul_cancel_right c a))

def corollary_8_5_3 (semilocal : Semilocal B) (b : B) :
    ConnectedCovers B ≌ OrbitCategory (FundamentalGroup B b) := by
  letI := corollary_8_5_1 semilocal b
  let fiberFunctor := fiberAt b
  let realization : OrbitCategory (FundamentalGroup B b) ⥤ ConnectedCovers B := {
    obj := fromCosets b
    map := fun f => InducedCategory.homMk (fiberFunctor.inv.map f.hom)
    map_id := fun X => InducedCategory.hom_ext (fiberFunctor.inv.map_id _)
    map_comp := fun f g => InducedCategory.hom_ext (fiberFunctor.inv.map_comp _ _) }
  letI : realization.IsEquivalence := by
    refine ⟨⟨fun {X Y f g} eq => by
      have underlying := congrArg (fun arrow : realization.obj X ⟶ realization.obj Y => arrow.hom) eq
      exact InducedCategory.hom_ext (fiberFunctor.inv.map_injective underlying)⟩,
      ⟨fun {X Y} f => ⟨InducedCategory.homMk (fiberFunctor.inv.preimage f.hom),
        InducedCategory.hom_ext (fiberFunctor.inv.map_preimage _)⟩⟩,⟨fun P => ?_⟩⟩
    let Q : ConnectedCoverObject B := P
    letI := Q.property
    obtain ⟨x⟩ := ((p181_l28 Q.val b).mp Q.property).1
    exact ⟨imageAt Q.val.covering x,⟨InducedCategory.isoMk
      (fiberFunctor.preimageIso (fiberFunctor.objObjPreimageIso _ ≪≫ p181_l29 Q.val x))⟩⟩
  exact realization.asEquivalence.symm
abbrev ConnectedCoverClassification := @corollary_8_5_3

end Laures.ABasicCourseInTopology.Chapter08
