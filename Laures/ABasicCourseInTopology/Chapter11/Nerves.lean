import Laures.ABasicCourseInTopology.Chapter11.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Functor.Currying

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial MonoidalCategory
universe u

abbrev p240_l16 := nerveFunctor.{u,u}
abbrev CategoricalNerve := p240_l16

def p240_l13 : Cat.{u,u} ⥤ TopCat.{u} := CategoricalNerve ⋙ SSet.toTop
abbrev ClassifyingSpace := p240_l13

abbrev p240_l22 (n : ℕ) : (Δ[n] : SSet.{u}) ≅ nerve (ULift.{u} (Fin (n + 1))) :=
  SSet.stdSimplex.isoNerve n
abbrev OrdinalNerve := p240_l22

variable (C D : Type u) [SmallCategory C] [SmallCategory D]

abbrev p240_l23 (n : ℕ) : (nerve C) _⦋n⦌ ≃ (Fin (n + 1) ⥤ C) := Equiv.refl _
abbrev NerveDiagrams := p240_l23

abbrev p240_l24_objects : (nerve C) _⦋0⦌ ≃ C := nerveEquiv
abbrev NerveObjects := p240_l24_objects
abbrev p240_l24_arrows : (nerve C) _⦋1⦌ ≃ Arrow C := ComposableArrows.arrowEquiv
abbrev NerveArrows := p240_l24_arrows

abbrev p240_l26 (n : ℕ) : (nerve C) _⦋n⦌ ≃ SSet.Path (nerve C) n :=
  (Nerve.strictSegal C).spineEquiv n
abbrev ComposableStrings := p240_l26

def p240_l30 : nerve (C × D) ≅ nerve C ⊗ nerve D :=
  NatIso.ofComponents (fun degree => Equiv.toIso {
    toFun := fun diagram =>
      (diagram ⋙ CategoryTheory.Prod.fst C D, diagram ⋙ CategoryTheory.Prod.snd C D)
    invFun := fun pair => pair.1.prod' pair.2
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }) (fun {_ _} _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
abbrev NerveProducts := p240_l30

abbrev p240_l32 : SSet.hoFunctor ⊣ CategoricalNerve.{u} := nerveAdjunction
abbrev NerveRightAdjoint := p240_l32

def p240_l34 : Arrow (C ⥤ D) ≃ (C × Fin 2 ⥤ D) :=
  ComposableArrows.arrowEquiv.symm.trans Functor.curryingFlipEquiv
abbrev TransformationCylinder := p240_l34

variable {C D}

def ordinalIso (n : ℕ) : (Δ[n] : SSet.{u}) ≅ nerve (ULift.{u} (Fin (n + 1))) :=
  OrdinalNerve n

def p240_l35 {first second : C ⥤ D} (transformation : first ⟶ second) :
    nerve C ⊗ Δ[1] ⟶ nerve D :=
  nerve C ◁ (ordinalIso 1).hom ≫ (NerveProducts C _).inv ≫
    nerveMap (((𝟭 C).prod ULift.orderIso.monotone.functor) ⋙
      TransformationCylinder C D (Arrow.mk transformation))
abbrev NerveHomotopy := @p240_l35

theorem p240_l36 {first second : C ⥤ D} (transformation : first ⟶ second)
    (degree : SimplexCategoryᵒᵖ) (diagram : (nerve C).obj degree) :
    (NerveHomotopy transformation).app degree
        (diagram, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
      (nerveMap first).app degree diagram ∧
    (NerveHomotopy transformation).app degree
        (diagram, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1)) =
      (nerveMap second).app degree diagram := by
  constructor <;> apply Functor.ext (fun _ => rfl) <;>
    intro source target arrow <;>
    simp [NerveHomotopy, p240_l35, TransformationCylinder, p240_l34, NerveProducts, p240_l30,
      ordinalIso, OrdinalNerve, p240_l22, SSet.stdSimplex.isoNerve, nerveMap,
      Functor.curryingFlipEquiv, Functor.curryingEquiv, Functor.uncurry,
      ComposableArrows.arrowEquiv, Functor.mapComposableArrows]
abbrev CylinderEnds := @p240_l36

end Laures.ABasicCourseInTopology.Chapter11
