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
        refine ConcreteCategory.hom_ext _ _ fun value => ?_
        funext point
        exact ConcreteCategory.congr_hom
          (family.presheaf.map_comp inclusion (wholePoint (region := small.unop) point).op).symm
          value }

lemma pointFamilyIso (family : SetSheaf PointSpace.{u}) : IsIso (toPointFamily family) := by
  apply (ObjectProperty.isIso_hom_iff (toPointFamily family)).mp
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  rintro ⟨region⟩
  apply (isIso_iff_bijective _).mpr
  change Function.Bijective (fun (value : Sections family.presheaf region) (point : region) =>
    family.presheaf.map (wholePoint (region := region) point).op value)
  by_cases empty : region = ⊥
  · subst region
    letI := EmptySectionUnique family
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨default, funext fun point => False.elim point.property⟩⟩
  · have full : region = ⊤ := by
      apply top_unique
      obtain ⟨point, member⟩ := Set.nonempty_iff_ne_empty.mpr
        (show (region : Set PointSpace) ≠ ∅ from fun equality => empty (SetLike.ext' equality))
      exact (wholePoint (region := region) ⟨point, member⟩).le
    subst region
    let star : (⊤ : Opens PointSpace.{u}) := ⟨PUnit.unit, trivial⟩
    have evaluates (value : Sections family.presheaf ⊤) (point : (⊤ : Opens PointSpace)) :
        family.presheaf.map (wholePoint point).op value = value := by
      rw [show (wholePoint point).op = 𝟙 _ from Subsingleton.elim _ _]
      exact ConcreteCategory.congr_hom (family.presheaf.map_id _) value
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
    (fun family => @asIso _ _ _ _ (toPointFamily family) (pointFamilyIso family))
    (by
      intro source target arrow
      apply (TopCat.Sheaf.forget _ _).map_injective
      apply TopCat.Presheaf.ext
      intro region
      refine ConcreteCategory.hom_ext _ _ fun value => ?_
      funext point
      exact (ConcreteCategory.congr_hom (arrow.1.naturality (wholePoint point).op) value).symm)
  counitIso := NatIso.ofComponents (fun labels =>
    { hom := ↾fun values => values ⟨PUnit.unit, trivial⟩
      inv := ↾fun value _ => value
      hom_inv_id := by
        refine ConcreteCategory.hom_ext _ _ fun values => ?_
        funext point
        exact congrArg values (Subsingleton.elim ⟨PUnit.unit, trivial⟩ point)
      inv_hom_id := rfl }) (by intros; rfl)
  functor_unitIso_comp := by
    intro family
    change family.presheaf.map (wholePoint (region := ⊤) ⟨PUnit.unit, trivial⟩).op = 𝟙 _
    rw [show (wholePoint (region := ⊤) ⟨PUnit.unit, trivial⟩).op = 𝟙 _ from
      Subsingleton.elim _ _]
    exact family.presheaf.map_id _
abbrev SheavesOnPointAreSets := exercise_10_1_162

abbrev exercise_10_1_163 (region : Opens X) :
    SetSheaf X ⥤ SetSheaf (TopCat.of region) :=
  region.sheafRestrict
abbrev RestrictionToOpen := @exercise_10_1_163

def exercise_10_1_164 (source target : SetSheaf X) : SetSheaf X :=
  CategoryTheory.sheafHom source target
abbrev SheafOfLocalMorphisms := @exercise_10_1_164

-- The morphisms are between sheaves on the open set because of Errata Laures-033.
def p216_l06_corrected (source target : SetSheaf X) (region : Opens X) :
    Sections (SheafOfLocalMorphisms source target).presheaf region ≃
      ((RestrictionToOpen region).obj source ⟶ (RestrictionToOpen region).obj target) :=
  (region.sheafEquivOver (A := Type u)).fullyFaithfulFunctor.homEquiv
abbrev LocalMorphismsOnTheOpen := @p216_l06_corrected

end Laures.ABasicCourseInTopology.Chapter10
