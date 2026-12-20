import Laures.ABasicCourseInTopology.Chapter08.Sheets
import Laures.ABasicCourseInTopology.Chapter05.Orbits
import Mathlib.CategoryTheory.Endomorphism

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Chapter05
universe u v
variable {B : Type u} [TopologicalSpace B] {X : Type*} [TopologicalSpace X]

structure Cover (B : Type u) [TopologicalSpace B] where
  total : Type v
  [top : TopologicalSpace total]
  p : total → B
  covering : Covering p

attribute [instance] Cover.top

abbrev OverMap (P Q : Cover.{u,v} B) :=
  {f : C(P.total,Q.total) // ∀ x, Q.p (f x) = P.p x}

instance definition_8_1_10 (B : Type u) [TopologicalSpace B] : Category (Cover.{u,v} B) where
  Hom P Q := OverMap P Q
  id P := ⟨ContinuousMap.id _,fun _ => rfl⟩
  comp {P Q R} f g := ⟨g.val.comp f.val,fun x => (g.property _).trans (f.property x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
abbrev CoverCategory := definition_8_1_10

def definition_8_1_11 (p : X → B) : Subgroup (X ≃ₜ X) where
  carrier := {e | ∀ x, p (e x) = p x}
  one_mem' := fun _ => rfl
  mul_mem' := fun firstOverBase secondOverBase x => (firstOverBase _).trans (secondOverBase x)
  inv_mem' := by
    intro e preservesProjection x
    change p (e.symm x) = p x
    exact (preservesProjection (e.symm x)).symm.trans (congrArg p (e.apply_symm_apply x))
abbrev Deck := @definition_8_1_11

instance deckAction (p : X → B) : MulAction (Deck p) X where
  smul e x := e.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance deckContinuous (p : X → B) : ContinuousConstSMul (Deck p) X :=
  ⟨fun e => e.val.continuous⟩

def p167_l16 (P : Cover B) : Aut P ≃* Deck P.p where
  toFun a := ⟨{
    toFun := a.hom.val
    invFun := a.inv.val
    left_inv := fun x => congrArg (fun f : OverMap P P => f.val x) a.hom_inv_id
    right_inv := fun x => congrArg (fun f : OverMap P P => f.val x) a.inv_hom_id
    continuous_toFun := a.hom.val.continuous
    continuous_invFun := a.inv.val.continuous },a.hom.property⟩
  invFun e := {
    hom := ⟨⟨e.val,e.val.continuous⟩,e.property⟩
    inv := ⟨⟨e.val.symm,e.val.symm.continuous⟩,(e⁻¹ : Deck P.p).property⟩
    hom_inv_id := Subtype.ext (ContinuousMap.ext fun x => e.val.symm_apply_apply x)
    inv_hom_id := Subtype.ext (ContinuousMap.ext fun x => e.val.apply_symm_apply x) }
  left_inv _ := Iso.ext rfl
  right_inv _ := Subtype.ext (Homeomorph.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Homeomorph.ext fun _ => rfl)
abbrev DeckAsAutomorphisms := @p167_l16

theorem p167_l19 (p : X → B) :
    letI : TopologicalSpace (Deck p) := ⊥
    DiscreteTopology (Deck p) ∧ Continuous (fun z : Deck p × X => z.1 • z.2) ∧
      ∀ (e : Deck p) (x : X), p (e • x) = p x := by
  letI : TopologicalSpace (Deck p) := ⊥
  letI : DiscreteTopology (Deck p) := ⟨rfl⟩
  exact ⟨inferInstance,continuous_prod_of_discrete_left.mpr fun e => e.val.continuous,
    fun e => e.property⟩
abbrev DiscreteDeckAction := @p167_l19

def p167_l20 {p : X → B} (coveringMap : Covering p) : C(OrbitSpace (Deck p) X,B) where
  toFun := Quotient.lift p (by rintro x y ⟨g,rfl⟩; exact g.property y)
  continuous_toFun := (p096_l26 (Deck p)).continuous_iff.mpr coveringMap.continuous
abbrev OrbitComparison := @p167_l20

theorem deckDeterminedAt {p : X → B} (coveringMap : Covering p) [PreconnectedSpace X]
    (x : X) {e f : Deck p} (agreeAtPoint : e.val x = f.val x) : e = f :=
  Subtype.ext (Homeomorph.ext <| congrFun (coveringMap.eq_of_comp_eq e.val.continuous f.val.continuous
    (funext fun z => (e.property z).trans (f.property z).symm) x agreeAtPoint))

end Laures.ABasicCourseInTopology.Chapter08
