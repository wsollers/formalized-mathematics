import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter01

open CategoryTheory

variable {C : Type*} [Category C] {X Y Z W : C}

theorem p015_l09 (f : X ⟶ Y) : (𝟙 X ≫ f) = f ∧ (f ≫ 𝟙 Y) = f :=
  ⟨Category.id_comp f, Category.comp_id f⟩
abbrev MorphismsHaveUnits := @p015_l09

theorem p015_l11 (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := Category.assoc f g h
abbrev AssociativeComposition := @p015_l11

abbrev p015_l18 (X : C) := X ⟶ X
abbrev Endomorphism := @p015_l18

abbrev p015_l36 (f : X ⟶ Y) := IsIso f
abbrev InvertibleArrow := @p015_l36

abbrev p016_l06 (f : X ⟶ Y) (g : Y ⟶ X) := g ≫ f = 𝟙 Y
abbrev IsSection := @p016_l06

end Lang.IntroductionToDifferentiableManifolds.Chapter01
