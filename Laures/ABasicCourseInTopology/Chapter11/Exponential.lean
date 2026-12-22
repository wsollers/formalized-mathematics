import Laures.ABasicCourseInTopology.Chapter11.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
universe u

abbrev definition_11_1_11_product (X Y : SSet.{u}) := X ⊗ Y
abbrev DegreewiseProduct := definition_11_1_11_product

def definition_11_1_11_hom (source target : SSet.{u}) : SSet.{u} where
  obj degree := SSet.stdSimplex.obj degree.unop ⊗ source ⟶ target
  map restriction := ↾fun family => SSet.stdSimplex.map restriction.unop ▷ source ≫ family
  map_id degree := by
    refine ConcreteCategory.hom_ext _ _ fun family => ?_
    change SSet.stdSimplex.map (𝟙 degree.unop) ▷ source ≫ family = family
    simp
  map_comp first second := by
    refine ConcreteCategory.hom_ext _ _ fun family => ?_
    change SSet.stdSimplex.map (second.unop ≫ first.unop) ▷ source ≫ family =
      SSet.stdSimplex.map second.unop ▷ source ≫ SSet.stdSimplex.map first.unop ▷ source ≫ family
    rw [SSet.stdSimplex.map_comp, comp_whiskerRight, Category.assoc]
abbrev MappingObject := definition_11_1_11_hom

variable {X Y Z : SSet.{u}}

def transpose (pairing : X ⊗ Y ⟶ Z) : X ⟶ MappingObject Y Z where
  app degree := ↾fun simplex => SSet.yonedaEquiv.symm simplex ▷ Y ≫ pairing
  naturality source target restriction := by
    refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
    change SSet.yonedaEquiv.symm (X.map restriction simplex) ▷ Y ≫ pairing =
      SSet.stdSimplex.map restriction.unop ▷ Y ≫ SSet.yonedaEquiv.symm simplex ▷ Y ≫ pairing
    rw [← SSet.yonedaEquiv_symm_naturality_left restriction.unop, comp_whiskerRight,
      Category.assoc]

def evaluateTranspose (family : X ⟶ MappingObject Y Z) : X ⊗ Y ⟶ Z where
  app degree := ↾fun pair =>
    (family.app degree pair.1).app degree (SSet.stdSimplex.objEquiv.symm (𝟙 _), pair.2)
  naturality source target restriction := by
    refine ConcreteCategory.hom_ext _ _ fun pair => ?_
    obtain ⟨simplex, argument⟩ := pair
    have compatibility : family.app target (X.map restriction simplex) =
        SSet.stdSimplex.map restriction.unop ▷ Y ≫ family.app source simplex :=
      ConcreteCategory.congr_hom (family.naturality restriction) simplex
    change (family.app target (X.map restriction simplex)).app target
      (SSet.stdSimplex.objEquiv.symm (𝟙 _), Y.map restriction argument) =
      Z.map restriction ((family.app source simplex).app source
        (SSet.stdSimplex.objEquiv.symm (𝟙 _), argument))
    rw [compatibility]
    exact ConcreteCategory.congr_hom ((family.app source simplex).naturality restriction)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _), argument)

def theorem_11_1_12 (X Y Z : SSet.{u}) : (X ⊗ Y ⟶ Z) ≃ (X ⟶ MappingObject Y Z) where
  toFun := transpose
  invFun := evaluateTranspose
  left_inv pairing := by
    apply SSet.hom_ext
    intro degree
    refine ConcreteCategory.hom_ext _ _ fun pair => ?_
    change pairing.app degree (X.map (𝟙 degree) pair.1, pair.2) = _
    rw [X.map_id]; rfl
  right_inv family := by
    apply SSet.hom_ext
    intro degree
    refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
    apply SSet.hom_ext
    intro probe
    refine ConcreteCategory.hom_ext _ _ fun pair => ?_
    obtain ⟨arrow, argument⟩ := pair
    let restriction : degree ⟶ probe := (SSet.stdSimplex.objEquiv arrow).op
    have compatibility : family.app probe (X.map restriction simplex) =
        SSet.stdSimplex.map restriction.unop ▷ Y ≫ family.app degree simplex :=
      ConcreteCategory.congr_hom (family.naturality restriction) simplex
    change (family.app probe (X.map restriction simplex)).app probe
      (SSet.stdSimplex.objEquiv.symm (𝟙 _), argument) = _
    rw [compatibility]; rfl
abbrev SimplicialCurrying := theorem_11_1_12

def changeFamily {Y' Z' : SSet.{u}} (input : Y' ⟶ Y) (output : Z ⟶ Z') :
    MappingObject Y Z ⟶ MappingObject Y' Z' where
  app degree := ↾fun family => SSet.stdSimplex.obj degree.unop ◁ input ≫ family ≫ output
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun family => ?_
    rfl

theorem p229_l17 {X' Y' Z' : SSet.{u}} (pre : X' ⟶ X) (input : Y' ⟶ Y)
    (output : Z ⟶ Z') (pairing : X ⊗ Y ⟶ Z) :
    transpose ((pre ⊗ₘ input) ≫ pairing ≫ output) =
      pre ≫ transpose pairing ≫ changeFamily input output := by
  apply SSet.hom_ext
  intro degree
  refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
  change SSet.yonedaEquiv.symm simplex ▷ Y' ≫ _ =
    _ ◁ input ≫ (SSet.yonedaEquiv.symm (pre.app degree simplex) ▷ Y ≫ pairing) ≫ output
  rw [← SSet.yonedaEquiv_symm_comp]
  rfl
abbrev CurryingNaturality := @p229_l17

theorem exercise_11_1_172 (left : Z ⟶ X) (right : Z ⟶ Y) :
    ∃! pairing : Z ⟶ X ⊗ Y, pairing ≫ fst X Y = left ∧ pairing ≫ snd X Y = right :=
  ⟨lift left right, ⟨lift_fst _ _, lift_snd _ _⟩, fun pairing projections =>
    CartesianMonoidalCategory.hom_ext _ _ (projections.1.trans (lift_fst _ _).symm)
      (projections.2.trans (lift_snd _ _).symm)⟩
abbrev DegreewiseProductUniversal := @exercise_11_1_172

def exercise_11_1_173 (X Y Z : SSet.{u}) :
    MappingObject (X ⊗ Y) Z ≅ MappingObject X (MappingObject Y Z) :=
  NatIso.ofComponents (fun degree =>
    ((Iso.homCongr (α_ (SSet.stdSimplex.obj degree.unop) X Y).symm (Iso.refl Z)).trans
      (SimplicialCurrying _ Y Z)).toIso) (by
    intro source target restriction
    refine ConcreteCategory.hom_ext _ _ fun family => ?_
    apply SSet.hom_ext
    intro degree
    refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
    change (SSet.yonedaEquiv.symm simplex ▷ Y ≫ _) =
      SSet.yonedaEquiv.symm ((SSet.stdSimplex.map restriction.unop).app degree simplex) ▷ Y ≫ _
    rw [← SSet.yonedaEquiv_symm_comp]
    rfl)
abbrev InternalCurrying := exercise_11_1_173

end Laures.ABasicCourseInTopology.Chapter11
