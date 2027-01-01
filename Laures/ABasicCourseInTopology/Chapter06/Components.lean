import Laures.ABasicCourseInTopology.Chapter06.Paths
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Laures.ABasicCourseInTopology.Chapter05.Actions

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open CategoryTheory ZerothHomotopy Function
universe u v
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev definition_6_2_1 (x y : X) := Joined x y
abbrev Connectable := @definition_6_2_1

theorem p113_l19 (x y : X) : Joined x y ↔ Nonempty (Path x y) := Iff.rfl
abbrev InhabitedPathFiber := @p113_l19

def definition_6_2_1_space (X : Type*) [TopologicalSpace X] := ∀ x y : X, Joined x y
abbrev PairwiseJoined := definition_6_2_1_space

theorem theorem_6_2_2_counterexample : PairwiseJoined Empty ∧ ¬ ConnectedSpace Empty :=
  ⟨(fun x => nomatch x), fun h => h.toNonempty.elim nofun⟩
abbrev EmptyPairwiseJoined := theorem_6_2_2_counterexample

-- `[Nonempty X]` added because of Errata Laures-003.
theorem theorem_6_2_2_corrected [Nonempty X] (h : PairwiseJoined X) : ConnectedSpace X := by
  letI : PathConnectedSpace X := ⟨inferInstance,h⟩
  infer_instance
abbrev InhabitedPathConnectedImpliesConnected := @theorem_6_2_2_corrected

theorem p113_l26 {D : Type*} [TopologicalSpace D] [DiscreteTopology D] (f : C(X,D))
    {x y : X} (h : Joined x y) : f x = f y := by
  obtain ⟨p⟩ := h
  simpa using Chapter03.p051_l09 (fun t => f (p t)) (f.continuous.comp p.continuous) 0 1
abbrev PathPreservesDiscreteValue := @p113_l26

theorem remark_6_2_3 : Equivalence (Joined (X := X)) :=
  ⟨Joined.refl, Joined.symm, Joined.trans⟩
abbrev JoiningEquivalence := @remark_6_2_3

abbrev definition_6_2_4 (X : Type*) [TopologicalSpace X] := ZerothHomotopy X
abbrev Components := definition_6_2_4

theorem p114_l19 (x y : X) : mk x = mk y ↔ y ∈ pathComponent x :=
  ⟨fun e => Quotient.exact e, fun h => Quotient.sound h⟩
abbrev ComponentEquality := @p114_l19

def p114_l21 (f : C(X,Y)) : Components X → Components Y :=
  ZerothHomotopy.lift (fun x => mk (f x)) fun _ _ p => sound (p.map f.continuous)
abbrev OnComponents := @p114_l21

abbrev definition_6_2_5 (A : Type*) (B : Type*) [Category A] [Category B] := A ⥤ B
abbrev Functors := definition_6_2_5

theorem p115_l05 {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    F.map (𝟙 x) = 𝟙 (F.obj x) ∧ F.map (f ≫ g) = F.map f ≫ F.map g :=
  ⟨F.map_id _,F.map_comp _ _⟩
abbrev FunctorLaws := @p115_l05

def example_6_2_6_group {A : Type*} [Groupoid A] (x : A) : Group (CategoryTheory.End x) :=
  inferInstance
abbrev VertexGroup := @example_6_2_6_group

def example_6_2_6 (G H : Type*) [Group G] [Group H] :
    (G →* H) ≃ (SingleObj G ⥤ SingleObj H) := SingleObj.mapHom G H
abbrev SingleObjectGroupFunctors := example_6_2_6

def example_6_2_7 : TopCat.{u} ⥤ Type u where
  obj X := Components X
  map f := TypeCat.ofHom (p114_l21 f.hom)
  map_id X := by ext z; obtain ⟨x,rfl⟩ := mk_surjective z; rfl
  map_comp f g := by ext z; obtain ⟨x,rfl⟩ := mk_surjective z; rfl
abbrev PathComponentFunctor := example_6_2_7

def example_6_2_7_paths : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Paths X)
  map f := TopCat.ofHom ⟨f.hom.comp,ContinuousMap.continuous_postcomp f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev PathSpaceFunctor := example_6_2_7_paths

theorem remark_6_2_8 (f : C(X,Y)) (hf : Surjective f) : Surjective (p114_l21 f) := by
  intro z
  obtain ⟨y,rfl⟩ := mk_surjective z
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨mk x,rfl⟩
abbrev ComponentsPreserveSurjections := @remark_6_2_8

def theorem_6_2_9 : Components (X × Y) ≃ Components X × Components Y :=
  Equiv.ofBijective
    (fun c => (p114_l21 (ContinuousMap.fst : C(X × Y,X)) c,p114_l21 ContinuousMap.snd c)) (by
      constructor
      · intro c d h
        obtain ⟨x,rfl⟩ := mk_surjective c
        obtain ⟨y,rfl⟩ := mk_surjective d
        have a : Joined x.1 y.1 := (p114_l19 _ _).mp (congrArg Prod.fst h)
        have b : Joined x.2 y.2 := (p114_l19 _ _).mp (congrArg Prod.snd h)
        exact sound (a.somePath.prod b.somePath)
      · rintro ⟨c,d⟩
        obtain ⟨x,rfl⟩ := mk_surjective c
        obtain ⟨y,rfl⟩ := mk_surjective d
        exact ⟨mk (x,y),rfl⟩)
abbrev ComponentsOfProduct := @theorem_6_2_9

section Groups
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def componentMul : Components G → Components G → Components G :=
  Quotient.map₂ (sa := pathSetoid G) (sb := pathSetoid G) (sc := pathSetoid G) (· * ·)
    (fun _ _ h _ _ k => Joined.mul h k)

def example_6_2_10 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Group (Components G) where
  mul := componentMul
  one := mk 1
  inv := Quotient.map (sa := pathSetoid G) (sb := pathSetoid G) Inv.inv (fun _ _ h => Joined.inv h)
  mul_assoc a b c := by
    obtain ⟨x,rfl⟩ := mk_surjective a
    obtain ⟨y,rfl⟩ := mk_surjective b
    obtain ⟨z,rfl⟩ := mk_surjective c
    exact congrArg mk (mul_assoc x y z)
  one_mul a := by obtain ⟨x,rfl⟩ := mk_surjective a; exact congrArg mk (one_mul x)
  mul_one a := by obtain ⟨x,rfl⟩ := mk_surjective a; exact congrArg mk (mul_one x)
  inv_mul_cancel a := by obtain ⟨x,rfl⟩ := mk_surjective a; exact congrArg mk (inv_mul_cancel x)
abbrev ComponentGroup := example_6_2_10

theorem p116_l30 (x y : G) : componentMul (mk x) (mk y) = mk (x*y) := rfl
abbrev MultiplyRepresentatives := @p116_l30

end Groups

attribute [local instance] Chapter05.autTopology

def p117_l04 (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Group (Components (X ≃ₜ X)) := by
  letI := (Chapter05.theorem_5_1_8 X).1
  exact example_6_2_10 _
abbrev MappingClassGroup := p117_l04

theorem theorem_6_2_11 :
    Bijective (Sum.elim
      (p114_l21 (⟨Sum.inl,continuous_inl⟩ : C(X,X ⊕ Y)))
      (p114_l21 (⟨Sum.inr,continuous_inr⟩ : C(Y,X ⊕ Y)))) := by
  let l : X → X ⊕ Y := Sum.inl
  let r : Y → X ⊕ Y := Sum.inr
  have diff (x : X) (y : Y) (e : mk (l x) = mk (r y)) : False := by
    exact Bool.false_ne_true.symm (p113_l26
      (⟨Sum.elim (fun _ => true) (fun _ => false),continuous_const.sumElim continuous_const⟩ :
        C(X ⊕ Y,Bool)) ((p114_l19 _ _).mp e))
  constructor
  · rintro (a|a) (b|b) h <;> obtain ⟨x,rfl⟩ := mk_surjective a <;>
      obtain ⟨y,rfl⟩ := mk_surjective b
    · exact congrArg Sum.inl (congrArg (p114_l21
        (⟨Sum.elim id (fun _ => x),continuous_id.sumElim continuous_const⟩ : C(X ⊕ Y,X))) h)
    · exact (diff x y h).elim
    · exact (diff y x h.symm).elim
    · exact congrArg Sum.inr (congrArg (p114_l21
        (⟨Sum.elim (fun _ => x) id,continuous_const.sumElim continuous_id⟩ : C(X ⊕ Y,Y))) h)
  · intro c
    obtain ⟨x|y,rfl⟩ := mk_surjective c
    · exact ⟨.inl (mk x),rfl⟩
    · exact ⟨.inr (mk y),rfl⟩
abbrev ComponentsOfSum := @theorem_6_2_11

theorem exercise_6_2_101 {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {x y : A} (f : x ⟶ y) [IsIso f] : IsIso (F.map f) := inferInstance
abbrev FunctorsPreserveIsomorphisms := @exercise_6_2_101

end Laures.ABasicCourseInTopology.Chapter06
