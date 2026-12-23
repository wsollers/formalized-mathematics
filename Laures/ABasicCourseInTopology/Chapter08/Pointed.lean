import Laures.ABasicCourseInTopology.Chapter08.Orbits
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Topology.Category.TopCat.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory
universe u v

abbrev p188_l25 := (forget TopCat.{u}).Elements
abbrev MarkedSpaces := p188_l25

abbrev p188_l27 := CategoryOfElements.structuredArrowEquivalence (forget TopCat.{u})
abbrev PointsAsArrows := p188_l27

private theorem composeMarkedLoops {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} {z : Z}
    (firstMark : f x = y) (secondMark : g y = z) (loop : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g firstMark).trans secondMark) loop =
      FundamentalGroup.mapOfEq g secondMark (FundamentalGroup.mapOfEq f firstMark loop) := by
  subst y; subst z
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
  obtain ⟨path⟩ := loop
  rfl

def p188_l30 : MarkedSpaces.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (FundamentalGroup X.1 X.2)
  map f := GrpCat.ofHom (FundamentalGroup.mapOfEq f.val.hom f.property)
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro loop
    change FundamentalGroup.mapOfEq (ContinuousMap.id X.1) (rfl : ContinuousMap.id X.1 X.2 = X.2) loop = loop
    rw [FundamentalGroup.mapOfEq_apply]
    obtain ⟨path⟩ := loop
    rfl
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext
    (composeMarkedLoops f.val.hom g.val.hom f.property g.property))
abbrev PointedFundamentalGroup := p188_l30

variable {G : Type u} [Group G]
abbrev underlying (G : Type u) [Group G] :=
  (evaluation (SingleObj G) (Type u)).obj (SingleObj.star G)
abbrev p188_l33 (G : Type u) [Group G] := (underlying G).Elements
abbrev PointedActions := p188_l33

def pointedCoset (H : Subgroup G) : PointedActions G :=
  ⟨cosets H,QuotientGroup.mk 1⟩

theorem p188_l38 (H K : Subgroup G) :
    Subsingleton (pointedCoset H ⟶ pointedCoset K) ∧
    (Nonempty (pointedCoset H ⟶ pointedCoset K) ↔ H ≤ K) := by
  have mapOnCosets (f : pointedCoset H ⟶ pointedCoset K) (g : G) :
      f.val.app (SingleObj.star G) (QuotientGroup.mk g) = QuotientGroup.mk g := by
    let cosetMap (q : G ⧸ H) : G ⧸ K := f.val.app (SingleObj.star G) q
    have cosetIdentity := ConcreteCategory.congr_hom (f.val.naturality (X := SingleObj.star G)
      (Y := SingleObj.star G) g) (QuotientGroup.mk 1)
    change cosetMap (QuotientGroup.mk (g*1)) = g • cosetMap (QuotientGroup.mk 1) at cosetIdentity
    have preservesBasepoint : cosetMap (QuotientGroup.mk 1) = QuotientGroup.mk 1 := f.property
    rw [mul_one,preservesBasepoint] at cosetIdentity
    exact cosetIdentity.trans (congrArg (fun a : G => (QuotientGroup.mk a : G ⧸ K)) (mul_one g))
  refine ⟨⟨fun f g => Subtype.ext ?_⟩,?_⟩
  · refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun q => ?_)
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    exact (mapOnCosets f a).trans (mapOnCosets g a).symm
  constructor
  · rintro ⟨f⟩ a memberOfSource
    have cosetIdentity : (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk a :=
      QuotientGroup.eq.mpr (by simpa using memberOfSource)
    have equalInTarget := (mapOnCosets f 1).symm.trans
      ((congrArg (f.val.app (SingleObj.star G)) cosetIdentity).trans (mapOnCosets f a))
    simpa using QuotientGroup.eq.mp equalInTarget
  intro inclusion
  let inducedMap : G ⧸ H → G ⧸ K := Quotient.lift QuotientGroup.mk fun _ _ eq =>
    QuotientGroup.eq.mpr (inclusion (QuotientGroup.leftRel_apply.mp eq))
  refine ⟨⟨SingleObj.natTrans (F := cosets H) (G := cosets K) (↾inducedMap) ?_,rfl⟩⟩
  intro a
  refine ConcreteCategory.hom_ext _ _ fun q => ?_
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  rfl
abbrev PointedCosetMaps := @p188_l38

variable {B : Type u} [TopologicalSpace B]
abbrev p188_l31 (b : B) := (fiberAt b ⋙ underlying _).Elements
abbrev PointedCovers := @p188_l31

def p188_l32 (b : B) : PointedCovers b ⥤ PointedActions (FundamentalGroup B b) where
  obj P := ⟨(fiberAt b).obj P.1,P.2⟩
  map f := ⟨(fiberAt b).map f.val,f.property⟩
  map_id P := Subtype.ext ((fiberAt b).map_id P.1)
  map_comp f g := Subtype.ext ((fiberAt b).map_comp f.val g.val)
abbrev PointedTransport := @p188_l32

abbrev forgetConnected (B : Type u) [TopologicalSpace B] :=
  inducedFunctor (fun P : ConnectedCoverObject B => P.val)
abbrev PointedConnectedCovers (b : B) := (forgetConnected B ⋙ fiberAt b ⋙ underlying _).Elements

variable [ConnectedSpace B] [LocallyPathConnectedSpace B] {b : B}
theorem p188_l35 (semilocal : Semilocal B) (b : B) : (p188_l32 b).IsEquivalence := by
  let fiberFunctor := fiberAt b
  letI := corollary_8_5_1 semilocal b
  refine ⟨⟨fun {X Y f g} comparison => Subtype.ext (fiberFunctor.map_injective (congrArg Subtype.val comparison))⟩,
    ⟨fun {X Y} f => ?_⟩,⟨fun P => ?_⟩⟩
  · obtain ⟨g,mapsToGiven⟩ := fiberFunctor.map_surjective f.val
    refine ⟨⟨g,?_⟩,Subtype.ext mapsToGiven⟩
    change (underlying _).map (fiberFunctor.map g) X.2 = Y.2
    rw [mapsToGiven]; exact f.property
  · let comparison := fiberFunctor.objObjPreimageIso P.1
    exact ⟨⟨fiberFunctor.objPreimage P.1,(underlying _).map comparison.inv P.2⟩,
      ⟨CategoryOfElements.isoMk _ _ comparison
        (((underlying (FundamentalGroup B b)).mapIso comparison).toEquiv.apply_symm_apply P.2)⟩⟩
abbrev PointedClassification := @p188_l35

abbrev underlyingCover (P : PointedConnectedCovers b) : Cover.{u,u} B := (forgetConnected B).obj P.1
abbrev imageSubgroup (P : PointedConnectedCovers b) := imageAt (underlyingCover P).covering P.2

theorem pointedMapsIffInclusion (P Q : PointedConnectedCovers b) :
    Subsingleton (P ⟶ Q) ∧ (Nonempty (P ⟶ Q) ↔ imageSubgroup P ≤ imageSubgroup Q) := by
  let X := underlyingCover P
  let Y := underlyingCover Q
  let x : Fiber X.p b := P.2
  let y : Fiber Y.p b := Q.2
  letI sourceConnected : ConnectedSpace X.total := (show ConnectedCoverObject B from P.1).property
  letI := p177_l30 X.covering
  letI : PathConnectedSpace X.total := .of_locallyPathConnectedSpace
  have preservesMark (f : P ⟶ Q) : f.val.hom.val x.val = y.val := congrArg Subtype.val f.property
  have uniqueLift := @theorem_8_2_1 Y.total B X.total Y.top inferInstance X.top Y.p
    sourceConnected Y.covering
  refine ⟨⟨fun f g => Subtype.ext (InducedCategory.hom_ext (Subtype.ext
    (uniqueLift f.val.hom.val g.val.hom.val (funext fun z =>
      (f.val.hom.property z).trans (g.val.hom.property z).symm) x.val
      ((preservesMark f).trans (preservesMark g).symm))))⟩,?_⟩
  have liftingCriterion : (∃ f : C(X.total,Y.total), f x.val = y.val ∧ Y.p ∘ f = X.p) ↔
      imageAt X.covering x ≤ imageAt Y.covering y := by
    generalize firstMark : x = u
    generalize secondMark : y = v
    clear firstMark secondMark
    revert u v
    suffices ∀ {c : B} (u : Fiber X.p c) (v : Fiber Y.p c),
        (∃ f : C(X.total,Y.total), f u.val = v.val ∧ Y.p ∘ f = X.p) ↔
        imageAt X.covering u ≤ imageAt Y.covering v from this
    rintro c ⟨z,projectsToBase⟩ v
    change X.p z = c at projectsToBase
    subst c
    let projection : C(X.total,B) := ⟨X.p,X.covering.continuous⟩
    have sameMap : FundamentalGroup.mapOfEq projection (rfl : projection z = projection z) =
        FundamentalGroup.map projection z := by
      refine MonoidHom.ext fun loop => ?_
      rw [FundamentalGroup.mapOfEq_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    change _ ↔ (FundamentalGroup.mapOfEq projection (rfl : projection z = projection z)).range ≤
      imageAt Y.covering v
    rw [sameMap]
    exact p171_l35 Y.covering projection z v.val v.property
  constructor
  · rintro ⟨f⟩
    exact liftingCriterion.mp ⟨f.val.hom.val,preservesMark f,funext f.val.hom.property⟩
  intro inclusion
  obtain ⟨f,atMark,overBase⟩ := liftingCriterion.mpr inclusion
  exact ⟨⟨InducedCategory.homMk ⟨f,congrFun overBase⟩,Subtype.ext atMark⟩⟩

def p188_l41 (b : B) : PointedConnectedCovers b ⥤ Subgroup (FundamentalGroup B b) where
  obj := imageSubgroup
  map f := homOfLE ((pointedMapsIffInclusion _ _).2.mp ⟨f⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _
abbrev ImageSubgroupFunctor := @p188_l41

theorem imageEquivalence (b : B) [(fiberAt b).IsEquivalence] : (p188_l41 b).IsEquivalence := by
  refine ⟨⟨fun {X Y f g} _ => (pointedMapsIffInclusion X Y).1.elim f g⟩,⟨fun {X Y} f =>
    ⟨((pointedMapsIffInclusion X Y).2.mpr (leOfHom f)).some,Subsingleton.elim _ _⟩⟩,⟨fun H => ?_⟩⟩
  let P := fromCosets b H
  let cosetIso := ((fiberAt b).objObjPreimageIso (cosets H)).symm
  let identifyFiber : (FundamentalGroup B b ⧸ H) ≃ Fiber P.val.p b :=
    (cosetIso.app (SingleObj.star _)).toEquiv
  let x : Fiber P.val.p b := identifyFiber (QuotientGroup.mk 1)
  let Q : PointedConnectedCovers b := ⟨P,x⟩
  refine ⟨Q,⟨eqToIso ?_⟩⟩
  change imageAt P.val.covering x = H
  letI := P.val.covering.fundamentalGroupMulAction b
  rw [theorem_8_3_5_stabilizer]
  ext g
  have equivariance : identifyFiber (QuotientGroup.mk (g*1)) = g • x := ConcreteCategory.congr_hom
    (cosetIso.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _) g) (QuotientGroup.mk 1)
  rw [MulAction.mem_stabilizer_iff,← equivariance,mul_one]
  change identifyFiber _ = identifyFiber _ ↔ _
  rw [identifyFiber.injective.eq_iff,eq_comm,QuotientGroup.eq,inv_one,one_mul]

theorem p188_l40 (semilocal : Semilocal B) (b : B) : (p188_l41 b).IsEquivalence := by
  letI := corollary_8_5_1 semilocal b
  exact imageEquivalence b
abbrev ClassifyPointedConnected := @p188_l40

end Laures.ABasicCourseInTopology.Chapter08
