import Laures.ABasicCourseInTopology.Chapter11.Ordinals
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory SimplexCategory Simplicial Opposite
universe u v
variable {C : Type u} [Category.{v} C]

theorem corollary_11_1_4_unique (first second : SimplexCategory ⥤ C)
    (objects : ∀ ordinal, first.obj ordinal = second.obj ordinal)
    (faces : ∀ {n : ℕ} (index : Fin (n + 2)),
      first.map (δ index) ≫ eqToHom (objects _) = eqToHom (objects _) ≫ second.map (δ index))
    (folds : ∀ {n : ℕ} (index : Fin (n + 1)),
      first.map (σ index) ≫ eqToHom (objects _) = eqToHom (objects _) ≫ second.map (σ index)) :
    first = second := by
  have all := SimplexCategory.morphismProperty_eq_top
    (MorphismProperty.naturalityProperty (F₁ := first) (F₂ := second)
      (fun ordinal => eqToHom (objects ordinal))) faces folds
  refine CategoryTheory.Functor.ext objects ?_
  intro source target arrow
  have natural : first.map arrow ≫ eqToHom (objects target) =
      eqToHom (objects source) ≫ second.map arrow := all.symm.le arrow (by simp)
  rw [← Category.assoc, ← natural, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
abbrev FunctorDeterminedByGenerators := @corollary_11_1_4_unique

abbrev definition_11_1_5_simplicial (C : Type u) [Category.{v} C] := SimplicialObject C
abbrev ContravariantDiagrams := definition_11_1_5_simplicial
abbrev definition_11_1_5_cosimplicial (C : Type u) [Category.{v} C] := CosimplicialObject C
abbrev CovariantDiagrams := definition_11_1_5_cosimplicial
abbrev example_11_1_6_categories : CosimplicialObject Cat.{0,0} := SimplexCategory.toCat
abbrev OrdinalDiagram := example_11_1_6_categories
abbrev example_11_1_6_constant (object : C) : SimplicialObject C × CosimplicialObject C :=
  ((Functor.const _).obj object, (Functor.const _).obj object)
abbrev ConstantDiagrams := @example_11_1_6_constant

abbrev p227_l04 := SSet.{u}
abbrev SimplicialSets := p227_l04

theorem p227_l09 (X : SSet.{u}) (n : ℕ) :
    (∀ i j : Fin (n + 2), i ≤ j → X.δ j.succ ≫ X.δ i = X.δ i.castSucc ≫ X.δ j) ∧
    (∀ i j : Fin (n + 1), i ≤ j → X.σ j ≫ X.σ i.castSucc = X.σ i ≫ X.σ j.succ) ∧
    (∀ (i : Fin (n + 2)) (j : Fin (n + 1)), i ≤ j.castSucc →
      X.σ j.succ ≫ X.δ i.castSucc = X.δ i ≫ X.σ j) ∧
    (∀ i : Fin (n + 1), X.σ i ≫ X.δ i.castSucc = 𝟙 _ ∧ X.σ i ≫ X.δ i.succ = 𝟙 _) ∧
    (∀ (i : Fin (n + 2)) (j : Fin (n + 1)), j.castSucc < i →
      X.σ j.castSucc ≫ X.δ i.succ = X.δ i ≫ X.σ j) :=
  ⟨fun _ _ => X.δ_comp_δ, fun _ _ => X.σ_comp_σ, fun _ _ => X.δ_comp_σ_of_le,
    fun _ => ⟨X.δ_comp_σ_self, X.δ_comp_σ_succ⟩, fun _ _ => X.δ_comp_σ_of_gt⟩
abbrev SimplicialRelations := p227_l09

abbrev definition_11_1_7_degree (X : SSet.{u}) (n : ℕ) := X _⦋n⦌
abbrev Simplices := definition_11_1_7_degree
abbrev definition_11_1_7_faces (X : SSet.{u}) (n : ℕ) : Set (X _⦋n⦌) :=
  ⋃ index : Fin (n + 2), Set.range (X.δ index)
abbrev FaceImages := definition_11_1_7_faces
theorem definition_11_1_7_degeneracies (X : SSet.{u}) (n : ℕ) :
    X.degenerate (n + 1) = ⋃ index : Fin (n + 1), Set.range (X.σ index) :=
  X.degenerate_eq_iUnion_range_σ
abbrev DegenerateImages := definition_11_1_7_degeneracies
abbrev definition_11_1_7_map (X Y : SSet.{u}) := X ⟶ Y
abbrev SimplicialMaps := definition_11_1_7_map

theorem p227_l34 (X Y : SSet.{u}) (components : ∀ degree, X.obj degree ⟶ Y.obj degree) :
    (∃! transformation : X ⟶ Y, transformation.app = components) ↔
    (∀ {n : ℕ} (index : Fin (n + 2)), X.δ index ≫ components _ = components _ ≫ Y.δ index) ∧
    (∀ {n : ℕ} (index : Fin (n + 1)), X.σ index ≫ components _ = components _ ≫ Y.σ index) := by
  constructor
  · rintro ⟨transformation, rfl, _⟩
    exact ⟨fun index => transformation.naturality (δ index).op,
      fun index => transformation.naturality (σ index).op⟩
  · rintro ⟨faces, folds⟩
    have all := SimplexCategory.morphismProperty_eq_top
      (MorphismProperty.naturalityProperty (F₁ := X) (F₂ := Y) components).unop faces folds
    exact ⟨⟨components, fun _ _ arrow => all.symm.le arrow.unop (by simp)⟩, rfl,
      fun _ equal => NatTrans.ext equal⟩
abbrev GeneratorNaturality := p227_l34

abbrev p227_l37 := SSet.stdSimplex.{u}
abbrev RepresentableDiagram := p227_l37
abbrev definition_11_1_8 (n : ℕ) : SSet.{u} := Δ[n]
abbrev StandardSimplicialSimplex := definition_11_1_8

def p228_l06 (n m : ℕ) :
    (Δ[n] _⦋m⦌ : Type u) ≃ (Fin (m + 1) →o Fin (n + 1)) :=
  SSet.stdSimplex.objEquiv.trans homEquivOrderHom
abbrev SimplexAsIncreasingSequence := p228_l06

abbrev p228_l10 (n : ℕ) : (Δ[n] _⦋0⦌ : Type u) ≃ Fin (n + 1) :=
  SSet.stdSimplex.obj₀Equiv
abbrev SimplexVertices := p228_l10

def p228_l11 (n : ℕ) :
    (Δ[n] _⦋1⦌ : Type u) ≃ {pair : Fin (n + 1) × Fin (n + 1) // pair.1 ≤ pair.2} where
  toFun edge := ⟨(edge 0, edge 1), SSet.stdSimplex.monotone_apply edge (by decide)⟩
  invFun pair := SSet.stdSimplex.edge n _ _ pair.property
  left_inv edge := by apply SSet.stdSimplex.ext; intro index; fin_cases index <;> rfl
  right_inv _ := rfl
abbrev SimplexEdges := p228_l11

def p228_l12 (n : ℕ) : (Δ[n] _⦋2⦌ : Type u) ≃
    {triple : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) //
      triple.1 ≤ triple.2.1 ∧ triple.2.1 ≤ triple.2.2} where
  toFun triangle := ⟨(triangle 0, triangle 1, triangle 2),
    SSet.stdSimplex.monotone_apply triangle (by decide),
    SSet.stdSimplex.monotone_apply triangle (by decide)⟩
  invFun triple := SSet.stdSimplex.triangle _ _ _ triple.property.1 triple.property.2
  left_inv triangle := by apply SSet.stdSimplex.ext; intro index; fin_cases index <;> rfl
  right_inv _ := rfl
abbrev SimplexTriangles := p228_l12

def example_11_1_9 (m : ℕ) : Fin (m + 2) ≃ (Δ[1] _⦋m⦌ : Type u) :=
  Equiv.ofBijective _ SSet.stdSimplex.objMk₁_bijective
abbrev IntervalCuts := example_11_1_9

theorem p228_l17 {m : ℕ} (longer : Δ[1] _⦋m + 1⦌) (shorter : Δ[1] _⦋m⦌)
    (deleted : Fin (m + 2)) (copied : Fin (m + 1)) :
    (∀ position, Δ[1].δ deleted longer position = longer (deleted.succAbove position)) ∧
    (∀ position, Δ[1].σ copied shorter position = shorter (copied.predAbove position)) :=
  ⟨SSet.stdSimplex.δ_apply longer deleted, SSet.stdSimplex.σ_apply shorter copied⟩
abbrev IntervalDeletionAndDuplication := @p228_l17

def theorem_11_1_10 (X : SSet.{u}) (n : ℕ) : (Δ[n] ⟶ X) ≃ X _⦋n⦌ :=
  SSet.yonedaEquiv
abbrev SimplexEvaluation := theorem_11_1_10

def p228_l26 (object : C) (diagram : C ⥤ Type (max u v)) :
    (uliftCoyoneda.{u}.obj (op object) ⟶ diagram) ≃ diagram.obj object :=
  uliftCoyonedaEquiv
abbrev CovariantEvaluation := @p228_l26

theorem exercise_11_1_171 {n m : ℕ} (transformation : (Δ[n] : SSet.{u}) ⟶ Δ[m]) :
    ∃! arrow : ⦋n⦌ ⟶ ⦋m⦌, transformation = SSet.stdSimplex.map arrow :=
  ⟨SSet.stdSimplex.preimage transformation, (SSet.stdSimplex.map_preimage _).symm,
    fun _ equality => SSet.stdSimplex.map_injective
      (equality.symm.trans (SSet.stdSimplex.map_preimage _).symm)⟩
abbrev MapsBetweenRepresentables := @exercise_11_1_171

end Laures.ABasicCourseInTopology.Chapter11
