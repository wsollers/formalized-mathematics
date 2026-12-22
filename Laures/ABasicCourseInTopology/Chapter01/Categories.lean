import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sets.Opens

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open CategoryTheory Set Opposite
open scoped Topology
universe u v

section Spaces
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem remark_1_4_1 {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous (id : X → X) ∧ Continuous (g ∘ f) := ⟨continuous_id, hg.comp hf⟩
abbrev ContinuousComposition := @remark_1_4_1

theorem figure_1_5 (f : X → Y) (g : Y → Z) (W : Set Z) :
    f ⁻¹' (g ⁻¹' W) = (g ∘ f) ⁻¹' W := rfl
abbrev CompositePreimage := @figure_1_5

theorem p026_l36 : Nonempty (X ≃ₜ Y) ↔ ∃ f : X → Y, ∃ g : Y → X,
    Continuous f ∧ Continuous g ∧ g ∘ f = id ∧ f ∘ g = id := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e,e.symm,e.continuous,e.symm.continuous,funext e.symm_apply_apply,
      funext e.apply_symm_apply⟩
  · rintro ⟨f,g,hf,hg,l,r⟩
    exact ⟨{ toEquiv := ⟨f, g, congrFun l, congrFun r⟩
             continuous_toFun := hf
             continuous_invFun := hg }⟩
abbrev HomeomorphicByMutualInverses := @p026_l36

theorem p026_l42 (e : X ≃ₜ Y) : Function.Bijective e := e.bijective
abbrev HomeomorphismBijection := @p026_l42

theorem p026_l43 (A : Type*) [Nontrivial A] :
    Function.Bijective (id : A → A) ∧ Continuous[⊥,⊤] (id : A → A) ∧
    ¬ Continuous[⊤,⊥] (id : A → A) := by
  refine ⟨Function.bijective_id, continuous_id_of_le bot_le, fun h => ?_⟩
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  have ho : IsOpen[⊤] ({x} : Set A) := continuous_def.mp h {x} trivial
  rcases (TopologicalSpace.isOpen_top_iff _).mp ho with he|he
  · exact (singleton_nonempty x).ne_empty he
  · have hy : y ∈ ({x} : Set A) := by rw [he]; trivial
    exact hxy (mem_singleton_iff.mp hy).symm
abbrev DiscreteToIndiscreteBijection := p026_l43

theorem p027_l05 [CompactSpace X] [T2Space Y] {f : X → Y}
    (hc : Continuous f) (hb : Function.Bijective f) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨hc,hb⟩
abbrev CompactHausdorffBijection := @p027_l05
end Spaces

abbrev definition_1_4_2 (C : Type u) := Category.{v} C
abbrev CategoryStructure := definition_1_4_2

theorem p026_l04 (X : Type*) : ¬ Function.Surjective (fun x : X => ({x} : Set X)) ∧
    ∀ f : X → Set X, ¬ Function.Surjective f := by
  have cantor (f : X → Set X) (h : Function.Surjective f) : False := by
    obtain ⟨x,hx⟩ := h {x | x ∉ f x}
    have e := Set.ext_iff.mp hx x
    exact iff_not_self e
  exact ⟨cantor _,cantor⟩
abbrev NoUniversalEnumeration := p026_l04

abbrev p026_l08 (C : Type u) := SmallCategory C
abbrev SmallCategoryStructure := p026_l08

abbrev example_1_4_3_sets : LargeCategory (Type u) := inferInstance
abbrev CategoryOfTypes := example_1_4_3_sets
abbrev example_1_4_3_groups : LargeCategory GrpCat.{u} := inferInstance
abbrev CategoryOfGroups := example_1_4_3_groups
abbrev example_1_4_3_abelian : LargeCategory AddCommGrpCat.{u} := inferInstance
abbrev CategoryOfAbelianGroups := example_1_4_3_abelian
abbrev example_1_4_3_rings : LargeCategory RingCat.{u} := inferInstance
abbrev CategoryOfRings := example_1_4_3_rings
abbrev example_1_4_3_vectors (K : Type u) [Field K] :
    LargeCategory (ModuleCat.{u} K) := inferInstance
abbrev CategoryOfVectorSpaces := example_1_4_3_vectors
abbrev example_1_4_3_top : LargeCategory TopCat.{u} := inferInstance
abbrev CategoryOfSpaces := example_1_4_3_top

variable {C : Type u} [Category.{v} C] {X Y : C}

abbrev p026_l20 (C D : Type*) [Category C] [Category D] := C ⥤ D
abbrev FunctorsBetween := p026_l20

def p026_l22 (X Y : C) : (op X ⟶ op Y) ≃ (Y ⟶ X) := opEquiv _ _
abbrev ReversedArrows := @p026_l22

theorem definition_1_4_4 (f : X ⟶ Y) :
    IsIso f ↔ ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y :=
  ⟨fun h => h.out,fun h => ⟨h⟩⟩
abbrev InvertibleArrow := @definition_1_4_4

theorem p026_l33 {f : X ⟶ Y} {g h : Y ⟶ X}
    (hl : f ≫ g = 𝟙 X) (hr : h ≫ f = 𝟙 Y) : g = h := by
  calc
    g = (h ≫ f) ≫ g := by rw [hr,Category.id_comp]
    _ = h := by rw [Category.assoc,hl,Category.comp_id]
abbrev UniquenessOfInverse := @p026_l33

theorem p026_l34 {A B : TopCat} (f : A ⟶ B) : IsIso f ↔ IsHomeomorph f :=
  TopCat.isIso_iff_isHomeomorph f
abbrev TopologicalIsomorphism := @p026_l34

abbrev definition_1_4_5_end (X : C) := End X
abbrev Endomorphisms := @definition_1_4_5_end
abbrev definition_1_4_5_aut (X : C) := Aut X
abbrev Automorphisms := @definition_1_4_5_aut

theorem p027_l12 (X : C) (a b : Aut X) :
    (a*b).hom = b.hom ≫ a.hom ∧ (1 : Aut X).hom = 𝟙 X ∧ a*a⁻¹ = 1 :=
  ⟨rfl,rfl,mul_inv_cancel _⟩
abbrev AutomorphismGroupLaw := @p027_l12

def p027_l14 (n : ℕ) : Aut (Fin n) ≃* Equiv.Perm (Fin n) := Aut.mulEquivPerm
abbrev FiniteSymmetricGroup := p027_l14

def p027_l16 (K : Type*) [Field K] (n : ℕ) :
    Aut (ModuleCat.of K (Fin n → K)) ≃* LinearMap.GeneralLinearGroup K (Fin n → K) := by
  let e : Aut (ModuleCat.of K (Fin n → K)) ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
    { toFun := fun a => a.toLinearEquiv
      invFun := fun a => a.toModuleIso
      left_inv := fun a => by apply Aut.ext; ext x; rfl
      right_inv := fun a => by ext x; rfl
      map_mul' := fun a b => by ext x; rfl }
  exact e.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).symm
abbrev VectorAutomorphismGroup := p027_l16

def example_1_4_6 (G : Type*) [Group G] : G ≃* Aut (SingleObj.star G) :=
  toUnits.trans (Units.toAut G)
abbrev SingleObjectRealization := example_1_4_6

abbrev example_1_4_6_converse (D : Type u) [SmallGroupoid D] [Unique D] :
    Group (End (default : D)) := inferInstance
abbrev OneObjectArrowGroup := example_1_4_6_converse

def p027_l24 (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) : Retract X Y :=
  ⟨s,r,h⟩
abbrev SectionAndRetraction := @p027_l24

theorem p027_l34 {P : Type*} [PartialOrder P] (x y : P) :
    Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ x ≤ y) ∧ (Nonempty (x ≅ y) ↔ x = y) := by
  refine ⟨inferInstance, ⟨fun ⟨a⟩ => a.le,fun h => ⟨h.hom⟩⟩, ?_⟩
  exact ⟨fun ⟨e⟩ => le_antisymm e.hom.le e.inv.le,fun h => ⟨eqToIso h⟩⟩
abbrev ThinSkeletalOrder := @p027_l34

def p027_l34_converse (D : Type u) [SmallCategory D] [Quiver.IsThin D]
    (skeletal : ∀ x y : D, (x ≅ y) → x = y) : PartialOrder D where
  le x y := Nonempty (x ⟶ y)
  le_refl x := ⟨𝟙 x⟩
  le_trans _ _ _ h k := h.elim fun a => k.elim fun b => ⟨a ≫ b⟩
  le_antisymm x y h k := h.elim fun a => k.elim fun b =>
    skeletal x y ⟨a,b,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
abbrev OrderFromThinCategory := p027_l34_converse

theorem p027_l37 {P : Type*} [PartialOrder P] :
    (∀ x y : P, x ≤ y ∨ y ≤ x) ↔
    ∀ x y : P, Nonempty (x ⟶ y) ∨ Nonempty (y ⟶ x) := by
  exact ⟨fun h x y => (h x y).imp (p027_l34 x y).2.1.mpr (p027_l34 y x).2.1.mpr,
    fun h x y => (h x y).imp (p027_l34 x y).2.1.mp (p027_l34 y x).2.1.mp⟩
abbrev TotalComparability := @p027_l37

abbrev p027_l38 (A : Type*) [TopologicalSpace A] := TopologicalSpace.Opens A
abbrev OpenSetPoset := p027_l38

theorem p027_l39 :
    letI : TopologicalSpace Bool := ⊥
    ∃ U V : TopologicalSpace.Opens Bool, ¬ U ≤ V ∧ ¬ V ≤ U := by
  letI : TopologicalSpace Bool := ⊥
  refine ⟨⟨{false},trivial⟩,⟨{true},trivial⟩,?_,?_⟩
  · exact fun h => Bool.false_ne_true (h (show false ∈ ({false} : Set Bool) from rfl))
  · exact fun h => Bool.false_ne_true.symm (h (show true ∈ ({true} : Set Bool) from rfl))
abbrev IncomparableOpenSets := p027_l39

abbrev p027_l41 (n : ℕ) := Fin (n+1)
abbrev OrdinalCategory := p027_l41

theorem p027_l42 (n : ℕ) : Fintype.card (p027_l41 n) = n+1 ∧
    ∀ x y : p027_l41 n, Nonempty (x ⟶ y) ∨ Nonempty (y ⟶ x) :=
  ⟨Fintype.card_fin _, p027_l37.mp le_total⟩
abbrev SimplexVertexOrder := p027_l42

theorem exercise_1_4_21 {f : X ⟶ Y} {g h : Y ⟶ X}
    (hl : f ≫ g = 𝟙 X) (hr : h ≫ f = 𝟙 Y) : IsIso f ∧ g = h := by
  have he := p026_l33 hl hr
  exact ⟨⟨g, hl, he.symm ▸ hr⟩, he⟩
abbrev SeparateInversesCoincide := @exercise_1_4_21

end Laures.ABasicCourseInTopology.Chapter01
