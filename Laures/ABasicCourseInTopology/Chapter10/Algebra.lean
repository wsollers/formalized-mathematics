import Laures.ABasicCourseInTopology.Chapter10.Sections
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Topology.Sheaves.Forget

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}}

abbrev p222_l26 (X : TopCat.{u}) := X.Sheaf AddCommGrpCat.{u}
abbrev AbelianSheaves := p222_l26

theorem p222_l27 (family : X.Presheaf AddCommGrpCat.{u}) :
    family.IsSheaf ↔ TopCat.Presheaf.IsSheaf (X := X) (family ⋙ forget AddCommGrpCat) :=
  TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) family
abbrev AbelianGluingOnUnderlyingSets := @p222_l27

theorem p222_l28 (family : AbelianSheaves X) {small large : Opens X}
    (inside : small ≤ large) (first second : family.presheaf.obj (op large)) :
    family.presheaf.map (homOfLE inside).op (first + second) =
      family.presheaf.map (homOfLE inside).op first +
        family.presheaf.map (homOfLE inside).op second :=
  map_add (family.presheaf.map (homOfLE inside).op).hom first second
abbrev RestrictionIsAdditive := @p222_l28

abbrev p222_l30_rings (X : TopCat.{u}) := X.Sheaf RingCat.{u}
abbrev RingSheaves := p222_l30_rings

abbrev p222_l30_modules (scalars : RingSheaves X) := SheafOfModules.{u} scalars
abbrev ModuleSheaves := @p222_l30_modules

end Laures.ABasicCourseInTopology.Chapter10
