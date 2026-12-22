import Laures.ABasicCourseInTopology.Chapter07.Groupoids
import Laures.ABasicCourseInTopology.Chapter06.HomotopyCategory
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open CategoryTheory Chapter06 FundamentalGroupoidFunctor
open scoped ContinuousMap unitInterval
universe u v
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev p138_l07 {x y : X} (p : Path x y) := FundamentalGroup.fundamentalGroupMulEquivOfPath p
abbrev TransportBasepoint := @p138_l07

def p138_l10 (X : Type u) [TopologicalSpace X] : PathGroupoid X ⥤ GrpCat.{u} where
  obj a := GrpCat.of (End a)
  map p := GrpCat.ofHom (asIso p).conj.toMonoidHom
  map_id a := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro f
    change (asIso (𝟙 a)).conj f = f
    simp [Iso.conj_apply]
  map_comp p q := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro f
    change (asIso (p ≫ q)).conj f = (asIso q).conj ((asIso p).conj f)
    rw [show asIso (p ≫ q) = asIso p ≪≫ asIso q from Iso.ext rfl, Iso.trans_conj]
abbrev VertexGroupFunctor := p138_l10

abbrev p138_l14 := FundamentalGroupoid.fundamentalGroupoidFunctor
abbrev FundamentalFunctor := p138_l14

theorem p138_l17 (f : C(X,Y)) {x y : X} (p : Path x y) :
    (FundamentalGroupoid.map f).map (⟦p⟧ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      (⟦p.map f.continuous⟧ : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (f y)) := rfl
abbrev MapRepresentative := @p138_l17

theorem p138_l21 {f g : C(X,Y)} (h : FundamentalGroupoid.map f = FundamentalGroupoid.map g) :
    f = g := ContinuousMap.ext fun x => congrArg (fun F => (F.obj ⟨x⟩).as) h
abbrev DetectMapsOnObjects := @p138_l21

theorem p138_l24 (f : C(X,Y)) (G : PathGroupoid Y ⥤ PathGroupoid X)
    (h : FundamentalGroupoid.map f ⋙ G = 𝟭 _) (k : G ⋙ FundamentalGroupoid.map f = 𝟭 _) :
    Function.Bijective f := by
  let g : Y → X := fun y => (G.obj ⟨y⟩).as
  have l : Function.LeftInverse g f := fun x => congrArg (fun F => (F.obj ⟨x⟩).as) h
  have r : Function.RightInverse g f := fun y => congrArg (fun F => (F.obj ⟨y⟩).as) k
  exact ⟨l.injective,r.surjective⟩
abbrev StrictInverseForcesBijection := @p138_l24

variable {C D : Type*} [Category C] [Category D]

abbrev definition_7_1_9 (F G : C ⥤ D) := F ⟶ G
abbrev NaturalTransformation := @definition_7_1_9
abbrev definition_7_1_9_iso {F G : C ⥤ D} (a : F ⟶ G) := ∀ X, IsIso (a.app X)
abbrev PointwiseIsomorphism := @definition_7_1_9_iso

def theorem_7_1_10 {f g : C(X,Y)} (H : f.Homotopy g) :
    FundamentalGroupoid.map f ≅ FundamentalGroupoid.map g := asIso (homotopicMapsNatIso H)
abbrev HomotopyNaturalIso := @theorem_7_1_10

theorem p139_l18 {f g : C(X,Y)} (H : f.Homotopy g) {x y : X} (p : Path x y) :
    ((p.map f.continuous).trans (H.evalAt y)).Homotopic
      ((H.evalAt x).trans (p.map g.continuous)) :=
  Path.Homotopic.map_trans_evalAt H p
abbrev BoundarySquare := @p139_l18

def definition_7_1_11 (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)
abbrev HasQuasiInverse := @definition_7_1_11

theorem corollary_7_1_12 (e : X ≃ₕ Y) : HasQuasiInverse (FundamentalGroupoid.map e.toFun) := by
  refine ⟨FundamentalGroupoid.map e.invFun,⟨?_⟩,⟨?_⟩⟩
  · simpa only [FundamentalGroupoid.map_comp,FundamentalGroupoid.map_id]
      using theorem_7_1_10 e.left_inv.some
  · simpa only [FundamentalGroupoid.map_comp,FundamentalGroupoid.map_id]
      using theorem_7_1_10 e.right_inv.some
abbrev InducedEquivalence := @corollary_7_1_12

theorem p140_l10 :
    ∃ f g : C(Unit,I), f.Homotopic g ∧ FundamentalGroupoid.map f ≠ FundamentalGroupoid.map g := by
  refine ⟨.const _ 0,.const _ 1,ContinuousMap.homotopic_const_iff.mpr ⟨Path.id⟩,fun h => ?_⟩
  exact zero_ne_one (DFunLike.congr_fun (p138_l21 h) ())
abbrev StrictHomotopyInvarianceFails := p140_l10

def isoRelation (C D : Type*) [Category C] [Category D] : Setoid (C ⥤ D) where
  r F G := Nonempty (F ≅ G)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩,fun ⟨i⟩ => ⟨i.symm⟩,fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

structure HoGroupoids where
  bundle : Grpd.{u,u}

instance : Category HoGroupoids.{u} where
  Hom A B := Quotient (isoRelation A.bundle B.bundle)
  id A := Quotient.mk _ (𝟭 A.bundle)
  comp := Quotient.map₂ (fun F G => F ⋙ G) (by
    rintro _ _ ⟨i⟩ _ _ ⟨j⟩
    exact ⟨Functor.isoWhiskerRight i _ ≪≫ Functor.isoWhiskerLeft _ j⟩)
  id_comp f := Quotient.inductionOn f fun _ => rfl
  comp_id f := Quotient.inductionOn f fun _ => rfl
  assoc f g k := Quotient.inductionOn f fun _ =>
    Quotient.inductionOn g fun _ => Quotient.inductionOn k fun _ => rfl

def p140_l11 : HoTop.{u} ⥤ HoGroupoids.{u} where
  obj X := ⟨Grpd.of (PathGroupoid X.space)⟩
  map {X Y} := Quotient.map (fun f : C(X.space,Y.space) => FundamentalGroupoid.map f)
    (by rintro _ _ ⟨H⟩; exact ⟨theorem_7_1_10 H⟩)
  map_id _ := congrArg (Quotient.mk _) FundamentalGroupoid.map_id
  map_comp f g := Quotient.inductionOn f fun a => Quotient.inductionOn g fun b =>
    congrArg (Quotient.mk _) (FundamentalGroupoid.map_comp b a)
abbrev GroupoidsUpToNaturalIso := p140_l11

def objectIso (C : Type*) [Category C] : Setoid C where
  r a b := Nonempty (a ≅ b)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩,fun ⟨i⟩ => ⟨i.symm⟩,fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

def p140_l12 : HoGroupoids.{u} ⥤ Type u where
  obj A := Quotient (objectIso A.bundle)
  map {A B} := Quotient.lift (fun F : A.bundle ⥤ B.bundle =>
    ↾(Quotient.map (sa := objectIso A.bundle) (sb := objectIso B.bundle) F.obj
      (by rintro _ _ ⟨i⟩; exact ⟨F.mapIso i⟩))) (by
      rintro F G ⟨i⟩
      refine ConcreteCategory.hom_ext _ _ fun a => ?_
      exact Quotient.inductionOn a fun x => Quotient.sound ⟨i.app x⟩)
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound ⟨Iso.refl a⟩
  map_comp f g := by
    induction f using Quotient.inductionOn with
    | _ F =>
      induction g using Quotient.inductionOn with
      | _ G =>
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        induction x using Quotient.inductionOn with
        | _ a => exact Quotient.sound ⟨Iso.refl (G.obj (F.obj a))⟩
abbrev TakeIsoClasses := p140_l12

def isoComponents (X : Type*) [TopologicalSpace X] :
    Quotient (objectIso (PathGroupoid X)) ≃ Components X :=
  Quotient.congr (FundamentalGroupoid.equiv X) fun a b =>
    (remark_7_1_6 a.as b.as).trans ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem p140_l13 (f : C(X,Y)) (a : Quotient (objectIso (PathGroupoid X))) :
    isoComponents Y (Quotient.map (sa := objectIso (PathGroupoid X))
      (sb := objectIso (PathGroupoid Y)) (FundamentalGroupoid.map f).obj
      (by rintro _ _ ⟨i⟩; exact ⟨(FundamentalGroupoid.map f).mapIso i⟩) a) =
    p114_l21 f (isoComponents X a) := Quotient.inductionOn a fun _ => rfl
abbrev NaturalComponentFactorization := @p140_l13

abbrev p140_l16 (A : TopCat.{u}) (B : TopCat.{v}) := (prodIso A B).symm
abbrev ProductGroupoid := p140_l16

def definition_7_1_13 (F : C ⥤ D) := ∀ a b : C, Function.Bijective (F.map : (a ⟶ b) → _)
abbrev FullyFaithful := @definition_7_1_13
abbrev definition_7_1_13_ess (F : C ⥤ D) := F.EssSurj
abbrev EssentiallySurjective := @definition_7_1_13_ess

theorem theorem_7_1_14 (F : C ⥤ D) :
    HasQuasiInverse F ↔ FullyFaithful F ∧ F.EssSurj := by
  constructor
  · rintro ⟨G,⟨η⟩,⟨ε⟩⟩
    have h := Functor.IsEquivalence.mk' G η.symm ε
    exact ⟨fun _ _ => ⟨F.map_injective,F.map_surjective⟩,h.essSurj⟩
  · rintro ⟨h,k⟩
    letI : F.IsEquivalence := ⟨⟨fun {a b} => (h a b).1⟩,⟨fun {a b} => (h a b).2⟩,k⟩
    exact ⟨F.inv,⟨F.asEquivalence.unitIso.symm⟩,⟨F.asEquivalence.counitIso⟩⟩
abbrev EquivalenceCriterion := @theorem_7_1_14

abbrev Cluster (A : Type) := Related (⟨fun _ _ : A => True,fun _ => trivial,
  fun _ => trivial,fun _ _ => trivial⟩ : Setoid A)

def collapseTo {A B : Type} (b : Cluster B) : Cluster A ⥤ Cluster B where
  obj _ := b
  map _ := ⟨trivial⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def example_7_1_15 (i : Fin 3) : Cluster Unit ≌ Cluster (Fin 3) :=
  CategoryTheory.Equivalence.mk (collapseTo ⟨i⟩) (collapseTo ⟨()⟩)
    (NatIso.ofComponents (fun _ => (Groupoid.isoEquivHom ..).symm ⟨trivial⟩)
      (fun _ => rfl))
    (NatIso.ofComponents (fun _ => (Groupoid.isoEquivHom ..).symm ⟨trivial⟩)
      (fun _ => rfl))
abbrev ThreePointEquivalence := example_7_1_15

theorem figure_7_4 {A : Type} (a b : Cluster A) :
    Nonempty (a ≅ b) ∧ Subsingleton (End a) :=
  ⟨⟨(Groupoid.isoEquivHom ..).symm ⟨trivial⟩⟩,(p136_l22 a a).1⟩
abbrev TrivialPointGroups := @figure_7_4

theorem p141_l34 {A B : Type*} [Groupoid B] (s : A → B)
    (rep : ∀ b, ∃ a, Nonempty (s a ≅ b)) : HasQuasiInverse (inducedFunctor s) :=
  (theorem_7_1_14 _).mpr ⟨(fullyFaithfulInducedFunctor s).map_bijective,⟨rep⟩⟩
abbrev RepresentativesSuffice := @p141_l34

def includePoint (x : X) : SingleObj (FundamentalGroup X x) ⥤ PathGroupoid X where
  obj _ := ⟨x⟩
  map p := p
  map_id _ := rfl
  map_comp _ _ := rfl

theorem p142_l04 (x : X) :
    FullyFaithful (includePoint x) ∧ ((includePoint x).EssSurj ↔ PairwiseJoined X) := by
  refine ⟨fun _ _ => Function.bijective_id,?_,?_⟩
  · intro h
    have hx (y : X) : Joined x y := by
      obtain ⟨_,e⟩ := h.mem_essImage ⟨y⟩
      exact Quotient.exact ((remark_7_1_6 x y).mp e)
    exact fun a b => (hx a).symm.trans (hx b)
  · exact fun h => ⟨fun b => ⟨SingleObj.star _,(remark_7_1_6 x b.as).mpr
      (Quotient.sound (h x b.as))⟩⟩
abbrev PointInclusionCriterion := @p142_l04

theorem corollary_7_1_16 (h : PairwiseJoined X) (x : X) : HasQuasiInverse (includePoint x) :=
  (theorem_7_1_14 _).mpr ⟨(p142_l04 x).1,(p142_l04 x).2.mpr h⟩
abbrev OnePointSkeleton := @corollary_7_1_16

def corollary_7_1_17 (e : X ≃ₕ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  MulEquiv.ofBijective (FundamentalGroup.map e.toFun x)
    (((theorem_7_1_14 _).mp (corollary_7_1_12 e)).1 ⟨x⟩ ⟨x⟩)
abbrev BasedEquivalence := @corollary_7_1_17

abbrev definition_7_1_18 (X : Type*) [TopologicalSpace X] := SimplyConnectedSpace X
abbrev SimplyConnected := definition_7_1_18

theorem p142_l20 : SimplyConnectedSpace X ↔
    PairwiseJoined X ∧ ∃ x : X, Subsingleton (FundamentalGroup X x) := by
  constructor
  · intro h
    exact ⟨PathConnectedSpace.joined,Classical.arbitrary X,inferInstance⟩
  · rintro ⟨h,x,k⟩
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨⟨⟨x⟩,h⟩,fun y p => ?_⟩
    obtain ⟨q⟩ := h x y
    apply Path.Homotopic.Quotient.eq.mp
    exact (p138_l07 q).symm.injective (k.elim _ _)
abbrev OneTrivialVertexSuffices := @p142_l20

theorem example_7_1_19_contractible [ContractibleSpace X] : SimplyConnectedSpace X :=
  inferInstance
abbrev ContractibleSimplyConnected := @example_7_1_19_contractible

end Laures.ABasicCourseInTopology.Chapter07
