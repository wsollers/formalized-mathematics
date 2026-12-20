import Laures.ABasicCourseInTopology.Chapter10.Sections
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.Topology.Sheaves.Functors

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}}

abbrev PointSpace := TopCat.of PUnit.{u + 1}

def globalSections (X : TopCat.{u}) : SetSheaf X ⥤ Type u :=
  TopCat.Sheaf.forget _ X ⋙ (evaluation _ _).obj (op ⊤)

def pointFamily : Type u ⥤ SetSheaf PointSpace.{u} where
  obj labels := TopCat.sheafToType PointSpace labels
  map arrow := ObjectProperty.homMk { app := fun _ => ↾fun values => arrow ∘ values }
  map_id _ := rfl
  map_comp _ _ := rfl

def wholePoint {region : Opens PointSpace.{u}} (point : region) : ⊤ ⟶ region :=
  homOfLE fun other _ => (Subsingleton.elim point.val other) ▸ point.property

def toPointFamily (family : SetSheaf PointSpace.{u}) :
    family ⟶ pointFamily.obj ((globalSections PointSpace).obj family) :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun value point => family.presheaf.map (wholePoint point).op value
      naturality := by
        intro large small inclusion
        ext value point
        change family.presheaf.map (wholePoint point).op (family.presheaf.map inclusion value) =
          family.presheaf.map (wholePoint (inclusion.unop point)).op value
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl }

lemma pointFamilyIso (family : SetSheaf PointSpace.{u}) : IsIso (toPointFamily family) := by
  apply isIso_of_fully_faithful (TopCat.Sheaf.forget _ _)
  change IsIso (toPointFamily family).1
  apply NatIso.isIso_of_isIso_app
  rintro ⟨region⟩
  apply (isIso_iff_bijective _).mpr
  by_cases empty : region = ⊥
  · subst region
    letI := EmptySectionUnique family
    letI := EmptySectionUnique (pointFamily.obj ((globalSections PointSpace).obj family))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  · have full : region = ⊤ := by
      apply top_unique
      obtain ⟨point, member⟩ := Set.nonempty_iff_ne_empty.mpr
        (show (region : Set PointSpace) ≠ ∅ from fun equality => empty (SetLike.ext' equality))
      exact (wholePoint (region := region) ⟨point, member⟩).le
    subst region
    let star : (⊤ : Opens PointSpace.{u}) := ⟨PUnit.unit, trivial⟩
    have evaluates (value : Sections family.presheaf ⊤) (point : (⊤ : Opens PointSpace)) :
        family.presheaf.map (wholePoint point).op value = value := by
      rw [show (wholePoint point).op = 𝟙 _ from Subsingleton.elim _ _, Functor.map_id]
      rfl
    constructor
    · intro first second equality
      exact (evaluates first star).symm.trans ((congrFun equality star).trans (evaluates second star))
    · intro values
      exact ⟨values star, funext fun point =>
        (evaluates _ point).trans (congrArg values (Subsingleton.elim _ _))⟩

def exercise_10_1_162 : SetSheaf PointSpace.{u} ≌ Type u where
  functor := globalSections PointSpace
  inverse := pointFamily
  unitIso := NatIso.ofComponents
    (fun family => by
      letI := pointFamilyIso family
      exact asIso (toPointFamily family))
    (by
      intro source target arrow
      apply (TopCat.Sheaf.forget _ _).map_injective
      apply TopCat.Presheaf.ext
      intro region
      ext value point
      exact (ConcreteCategory.congr_hom (arrow.1.naturality (wholePoint point).op) value).symm)
  counitIso := NatIso.ofComponents (fun labels =>
    { hom := ↾fun values => values ⟨PUnit.unit, trivial⟩
      inv := ↾fun value _ => value
      hom_inv_id := by
        ext values point
        exact congrArg values (Subsingleton.elim _ _)
      inv_hom_id := rfl }) (by intros; rfl)
  functor_unitIso_comp := by
    intro family
    change family.presheaf.map (wholePoint (region := ⊤) ⟨PUnit.unit, trivial⟩).op = 𝟙 _
    rw [show (wholePoint (region := ⊤) ⟨PUnit.unit, trivial⟩).op = 𝟙 _ from
      Subsingleton.elim _ _, Functor.map_id]
abbrev SheavesOnPointAreSets := exercise_10_1_162

abbrev exercise_10_1_163 (region : Opens X) :
    SetSheaf X ⥤ SetSheaf (TopCat.of region) :=
  region.sheafRestrict
abbrev RestrictionToOpen := @exercise_10_1_163

def exercise_10_1_164 (source target : SetSheaf X) : SetSheaf X :=
  CategoryTheory.sheafHom source target
abbrev SheafOfLocalMorphisms := @exercise_10_1_164

def p216_l06_corrected (source target : SetSheaf X) (region : Opens X) :
    Sections (SheafOfLocalMorphisms source target).presheaf region ≃
      ((RestrictionToOpen region).obj source ⟶ (RestrictionToOpen region).obj target) :=
  (region.sheafEquivOver (A := Type u)).fullyFaithfulFunctor.homEquiv
abbrev LocalMorphismsOnTheOpen := @p216_l06_corrected

end Laures.ABasicCourseInTopology.Chapter10
