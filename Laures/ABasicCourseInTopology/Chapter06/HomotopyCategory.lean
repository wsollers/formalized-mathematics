import Laures.ABasicCourseInTopology.Chapter06.Homotopy

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open CategoryTheory ContinuousMap
universe u

structure HoTop where
  space : TopCat.{u}

def classComp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    Classes X Y → Classes Y Z → Classes X Z :=
  Quotient.map₂ (sa := homRelation X Y) (sb := homRelation Y Z) (sc := homRelation X Z)
    (fun f g => g.comp f) (fun _ _ hf _ _ hg => theorem_6_3_7 hf hg)

instance definition_6_3_8 : Category HoTop.{u} where
  Hom X Y := Classes X.space Y.space
  id X := classOf (ContinuousMap.id X.space)
  comp := classComp
  id_comp f := Quotient.inductionOn f fun _ => rfl
  comp_id f := Quotient.inductionOn f fun _ => rfl
  assoc f g k := Quotient.inductionOn f fun _ =>
    Quotient.inductionOn g fun _ => Quotient.inductionOn k fun _ => rfl
abbrev HomotopyCategory := definition_6_3_8

def p122_l20 : TopCat.{u} ⥤ HoTop.{u} where
  obj X := ⟨X⟩
  map f := classOf f.hom
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev PassToHomotopy := p122_l20

theorem p124_l04 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (a : Classes Unit X) :
    example_6_3_6_point (classComp a (classOf f)) = p114_l21 f (example_6_3_6_point a) :=
  Quotient.inductionOn a fun _ => rfl
abbrev PointClassesNatural := @p124_l04

theorem definition_6_3_9 {X Y : TopCat.{u}} (f : X ⟶ Y) :
    IsIso (p122_l20.map f) ↔ ∃ g : C(Y,X),
      (g.comp f.hom).Homotopic (ContinuousMap.id X) ∧
      (f.hom.comp g).Homotopic (ContinuousMap.id Y) := by
  constructor
  · intro h
    obtain ⟨g,hg,hg'⟩ := h.out
    obtain ⟨g,rfl⟩ := Quotient.exists_rep (show Classes Y X from g)
    exact ⟨g,(p121_l23 _ _).mp hg,(p121_l23 _ _).mp hg'⟩
  · rintro ⟨g,h,k⟩
    exact ⟨⟨classOf g,(p121_l23 _ _).mpr h,(p121_l23 _ _).mpr k⟩⟩
abbrev IsomorphismInHomotopyCategory := @definition_6_3_9

abbrev definition_6_3_9_spaces (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Nonempty (X ≃ₕ Y)
abbrev SameHomotopyType := definition_6_3_9_spaces

theorem definition_6_3_9_point (X : Type*) [TopologicalSpace X] :
    ContractibleSpace X ↔ SameHomotopyType X Unit :=
  ⟨fun h => ContractibleSpace.hequiv_unit X,fun ⟨e⟩ => e.contractibleSpace⟩
abbrev PointHomotopyType := definition_6_3_9_point

def p124_l22 : HoTop.{u} ⥤ Type u where
  obj X := Components X.space
  map {X Y} f := TypeCat.ofHom (Quotient.lift (fun g : C(X.space,Y.space) => p114_l21 g)
    (fun _ _ h => theorem_6_3_11 h) f)
  map_id X := by ext z; obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective z; rfl
  map_comp {X Y Z} f g := by
    refine Quotient.inductionOn (show Classes X.space Y.space from f) fun a => ?_
    refine Quotient.inductionOn (show Classes Y.space Z.space from g) fun b => ?_
    ext z; obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective z; rfl
abbrev ComponentsOnHomotopyCategory := p124_l22

theorem p124_l25 : p122_l20 ⋙ p124_l22 = example_6_2_7 := rfl
abbrev ComponentsFactorization := p124_l25

end Laures.ABasicCourseInTopology.Chapter06
