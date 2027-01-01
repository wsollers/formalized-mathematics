import Laures.ABasicCourseInTopology.Chapter10.Sections
import Mathlib.Topology.Sheaves.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}}

-- The index belongs to the presheaf, not to the open set, because of Errata Laures-032.
def p215_l23_corrected {Index : Type u} (families : Index → SetPresheaf X) (region : Opens X) :
    Sections (∏ᶜ families) region ≅ ((index : Index) → Sections (families index) region) :=
  piObjIso families (op region) ≪≫ Types.productIso _
abbrev ObjectwisePresheafProduct := @p215_l23_corrected

theorem p215_l30 {Index : Type u} (families : Index → SetSheaf X) :
    TopCat.Presheaf.IsSheaf (X := X) (∏ᶜ fun index => (families index).presheaf) :=
  TopCat.limit_isSheaf (Discrete.functor fun index => (families index).presheaf)
    (fun index => (families index.as).property)
abbrev ProductOfSheavesIsSheaf := @p215_l30

def exercise_10_1_161_pullback {left right base : SetPresheaf X}
    (first : left ⟶ base) (second : right ⟶ base) (region : Opens X) :
    Sections (pullback first second) region ≅
      pullback (first.app (op region)) (second.app (op region)) :=
  pullbackObjIso first second _
abbrev PullbackEvaluatedOnOpen := @exercise_10_1_161_pullback

theorem exercise_10_1_161_gluing {left right base : SetSheaf X}
    (first : left ⟶ base) (second : right ⟶ base) :
    TopCat.Presheaf.IsSheaf (X := X) (pullback first.1 second.1) := by
  apply TopCat.limit_isSheaf (cospan first.1 second.1)
  rintro (_ | _ | _)
  all_goals first | exact base.property | exact left.property | exact right.property
abbrev PullbackOfSheavesIsSheaf := @exercise_10_1_161_gluing

def exercise_10_1_161_pushout {base left right : SetPresheaf X}
    (first : base ⟶ left) (second : base ⟶ right) (region : Opens X) :
    Sections (pushout first second) region ≅
      pushout (first.app (op region)) (second.app (op region)) :=
  pushoutObjIso first second _
abbrev PushoutEvaluatedOnOpen := @exercise_10_1_161_pushout

namespace TwoPoints

abbrev base := TopCat.of Bool
abbrev initialFamily := TopCat.sheafToType base Empty
abbrev terminalFamily := TopCat.sheafToType base Unit

def collapse : initialFamily ⟶ terminalFamily :=
  ObjectProperty.homMk { app := fun _ => ↾fun _ _ => () }

abbrev doubled : SetPresheaf base := pushout collapse.1 collapse.1
abbrev firstCopy := pushout.inl collapse.1 collapse.1
abbrev secondCopy := pushout.inr collapse.1 collapse.1
def patch (point : Bool) : Opens base := ⟨{point}, isOpen_discrete _⟩
def unitSection (region : Opens base) : Sections terminalFamily.presheaf region := fun _ => ()
def first (region : Opens base) := firstCopy.app (op region) (unitSection region)
def second (region : Opens base) := secondCopy.app (op region) (unitSection region)

lemma distinct (point : Bool) : first (patch point) ≠ second (patch point) := by
  let domain := op (patch point)
  let leg := collapse.1.app domain
  let distinguish : pushout leg leg ⟶ Bool :=
    pushout.desc (↾fun _ => false) (↾fun _ => true) (by
      refine ConcreteCategory.hom_ext _ _ fun impossible => ?_
      exact Empty.elim (impossible ⟨point, rfl⟩))
  intro coincident
  have equality := congrArg (fun value => distinguish ((pushoutObjIso collapse.1 collapse.1
    domain).hom value)) coincident
  change ((firstCopy.app domain ≫ (pushoutObjIso collapse.1 collapse.1 domain).hom ≫
    distinguish) (unitSection _)) =
    ((secondCopy.app domain ≫ (pushoutObjIso collapse.1 collapse.1 domain).hom ≫
    distinguish) (unitSection _)) at equality
  simp only [firstCopy, secondCopy, distinguish, leg, inl_comp_pushoutObjIso_hom_assoc,
    inr_comp_pushoutObjIso_hom_assoc, pushout.inl_desc, pushout.inr_desc] at equality
  exact Bool.false_ne_true equality

lemma alternatives (region : Opens base) (value : Sections doubled region) :
    value = first region ∨ value = second region := by
  let comparison := pushoutObjIso collapse.1 collapse.1 (op region)
  rcases Types.eq_or_eq_of_isPushout (IsPushout.of_hasPushout _ _) (comparison.hom value) with
    ⟨localValue, agrees⟩ | ⟨localValue, agrees⟩
  · left
    have unique : localValue = unitSection region := funext fun _ => Subsingleton.elim _ _
    subst localValue
    apply comparison.toEquiv.injective
    exact agrees.symm.trans
      (ConcreteCategory.congr_hom (inl_comp_pushoutObjIso_hom collapse.1 collapse.1 (op region))
        (unitSection region)).symm
  · right
    have unique : localValue = unitSection region := funext fun _ => Subsingleton.elim _ _
    subst localValue
    apply comparison.toEquiv.injective
    exact agrees.symm.trans
      (ConcreteCategory.congr_hom (inr_comp_pushoutObjIso_hom collapse.1 collapse.1 (op region))
        (unitSection region)).symm

lemma agreeOffDiagonal (left right : Bool) (different : left ≠ right) :
    first (patch left ⊓ patch right) = second (patch left ⊓ patch right) := by
  let overlap := patch left ⊓ patch right
  let impossible : Sections initialFamily.presheaf overlap := fun point =>
    False.elim (different ((show point.val = left from point.property.1).symm.trans
      (show point.val = right from point.property.2)))
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (pushout.condition (f := collapse.1) (g := collapse.1)) (op overlap))
    impossible

def mixed (point : Bool) : Sections doubled (patch point) :=
  if point then second _ else first _

lemma restrictFirst {small large : Opens base} (inside : small ⟶ large) :
    doubled.map inside.op (first large) = first small :=
  (ConcreteCategory.congr_hom (firstCopy.naturality inside.op) (unitSection large)).symm

lemma restrictSecond {small large : Opens base} (inside : small ⟶ large) :
    doubled.map inside.op (second large) = second small :=
  (ConcreteCategory.congr_hom (secondCopy.naturality inside.op) (unitSection large)).symm

end TwoPoints

open TwoPoints in
theorem exercise_10_1_161_failure : ¬ doubled.IsSheaf := by
  intro glues
  have compatible : doubled.IsCompatible patch mixed := by
    intro left right
    cases left <;> cases right
    · rfl
    · exact (restrictFirst (Opens.infLELeft _ _)).trans
        ((agreeOffDiagonal false true Bool.false_ne_true).trans
          (restrictSecond (Opens.infLERight _ _)).symm)
    · exact (restrictSecond (Opens.infLELeft _ _)).trans
        ((agreeOffDiagonal true false Bool.false_ne_true.symm).symm.trans
          (restrictFirst (Opens.infLERight _ _)).symm)
    · rfl
  obtain ⟨value, glued, _⟩ := glues.isSheafUniqueGluing patch mixed compatible
  rcases alternatives _ value with rfl | rfl
  · exact distinct true ((restrictFirst (Opens.leSupr patch true)).symm.trans (glued true))
  · exact distinct false ((glued false).symm.trans (restrictSecond (Opens.leSupr patch false)))
abbrev PresheafPushoutCanFailToGlue := exercise_10_1_161_failure

end Laures.ABasicCourseInTopology.Chapter10
