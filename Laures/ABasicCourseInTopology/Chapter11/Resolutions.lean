import Laures.ABasicCourseInTopology.Chapter11.Barycentric
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite Topology
universe u

abbrev SpacePieces (diagram : SimplicialObject TopCat.{u}) :=
  Σ degree : SimplexCategory, (diagram.obj (op degree)) × GeometricSimplex degree.len

inductive SpaceRelation (diagram : SimplicialObject TopCat.{u}) :
    SpacePieces diagram → SpacePieces diagram → Prop
  | move {source target : SimplexCategory} (arrow : source ⟶ target)
      (label : diagram.obj (op target)) (weights : GeometricSimplex source.len) :
      SpaceRelation diagram ⟨source, diagram.map arrow.op label, weights⟩
        ⟨target, label, stdSimplex.map arrow.toOrderHom weights⟩

abbrev p232_l05 (diagram : SimplicialObject TopCat.{u}) := Quot (SpaceRelation diagram)
abbrev SpaceRealization := p232_l05

variable {U X : Type u} [TopologicalSpace U] [TopologicalSpace X]

def constantDiagram (X : Type u) [TopologicalSpace X] : SimplicialObject TopCat.{u} :=
  (Functor.const _).obj (TopCat.of X)

def p242_l04 (X : Type u) [TopologicalSpace X] :
    SpaceRealization (constantDiagram X) ≃ₜ X where
  toFun := Quot.lift (fun piece => piece.2.1) (by intro _ _ related; cases related; rfl)
  invFun point := Quot.mk _ ⟨⦋0⦌, point, stdSimplex.vertex 0⟩
  left_inv point := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨degree, label, weights⟩ := piece
      have move := Quot.sound (SpaceRelation.move (constantDiagram X)
        (SimplexCategory.const degree ⦋0⦌ 0) label weights)
      rw [Subsingleton.elim (stdSimplex.map _ weights)
        (stdSimplex.vertex (0 : Fin 1))] at move
      exact move.symm
  right_inv _ := rfl
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.mpr
    (continuous_sigma (fun _ => continuous_fst))
  continuous_invFun := continuous_quot_mk.comp
    (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))
abbrev RealizationOfConstantSpace := p242_l04

abbrev FiberTuples (projection : C(U,X)) (n : ℕ) :=
  {tuple : Fin (n + 1) → U // ∀ first second, projection (tuple first) = projection (tuple second)}

def p241_l19 (projection : C(U,X)) : SimplicialObject TopCat.{u} where
  obj degree := TopCat.of (FiberTuples projection degree.unop.len)
  map restriction := TopCat.ofHom {
    toFun := fun tuple => ⟨tuple.val ∘ restriction.unop.toOrderHom,
      fun first second => tuple.property _ _⟩
    continuous_toFun := (continuous_pi fun index =>
      (continuous_apply _).comp continuous_subtype_val).subtype_mk _ }
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev FiberResolution := @p241_l19

abbrev DoubleFiber (projection : C(U,X)) :=
  {pair : U × U // projection pair.1 = projection pair.2}

def p241_l22 (projection : C(U,X)) : FiberTuples projection 1 ≃ₜ DoubleFiber projection where
  toFun tuple := ⟨(tuple.val 0, tuple.val 1), tuple.property _ _⟩
  invFun pair := ⟨![pair.val.1, pair.val.2], by
    intro first second
    fin_cases first <;> fin_cases second <;> first | rfl | exact pair.property | exact pair.property.symm⟩
  left_inv tuple := by apply Subtype.ext; funext index; fin_cases index <;> rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_apply 0).comp continuous_subtype_val).prodMk
    ((continuous_apply 1).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro index
    fin_cases index
    · exact continuous_subtype_val.fst
    · exact continuous_subtype_val.snd
abbrev RelationArrows := @p241_l22

theorem p241_l24 (projection : C(U,X)) :
    Equivalence (fun first second => projection first = projection second) :=
  ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
abbrev EqualImageRelation := @p241_l24

theorem p241_l25 (relation : Setoid U) (first second : U) :
    Quotient.mk relation first = Quotient.mk relation second ↔ relation.r first second :=
  ⟨Quotient.exact, Quotient.sound⟩
abbrev RecoverRelationByProjection := @p241_l25

def p241_l36 (projection : C(U,X)) : FiberResolution projection ⟶ constantDiagram X where
  app degree := TopCat.ofHom ⟨fun tuple => projection (tuple.val 0),
    projection.continuous.comp ((continuous_apply _).comp continuous_subtype_val)⟩
  naturality source target restriction := by
    ext tuple
    exact tuple.property (restriction.unop.toOrderHom 0) 0
abbrev ResolutionAugmentation := @p241_l36

def p242_l09 (U : Type u) [TopologicalSpace U] (n : ℕ) :
    FiberTuples (ContinuousMap.const U (PUnit.unit : PUnit.{u + 1})) n ≃ₜ (Fin (n + 1) → U) where
  toFun := Subtype.val
  invFun tuple := ⟨tuple, fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _
abbrev TotalRelationTuples := p242_l09

def p242_l12 (U : Type u) [TopologicalSpace U] :
    FiberResolution (ContinuousMap.id U) ≅ constantDiagram U where
  hom := ResolutionAugmentation _
  inv := {
    app degree := TopCat.ofHom ⟨fun point => ⟨fun _ => point, fun _ _ => rfl⟩,
      (continuous_pi fun _ => continuous_id).subtype_mk _⟩
    naturality := by intros; rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext degree
    ext tuple : 1
    exact Subtype.ext (funext (fun index => tuple.property 0 index))
  inv_hom_id := by apply NatTrans.ext; rfl
abbrev IdentityResolution := p242_l12

def p242_l15 (U : Type u) [TopologicalSpace U] :
    SpaceRealization (FiberResolution (ContinuousMap.id U)) ≃ₜ U where
  toFun := Quot.lift (fun piece => piece.2.1.val 0) (by
    intro left right related
    cases related with
    | move arrow tuple weights => exact tuple.property _ _)
  invFun point := Quot.mk _ ⟨⦋0⦌, ⟨fun _ => point, fun _ _ => rfl⟩, stdSimplex.vertex 0⟩
  left_inv point := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨degree, tuple, weights⟩ := piece
      let singleton : FiberTuples (ContinuousMap.id U) 0 :=
        ⟨fun _ => tuple.val 0, fun _ _ => rfl⟩
      let collapse := SimplexCategory.const degree ⦋0⦌ 0
      have move := Quot.sound (SpaceRelation.move (FiberResolution (ContinuousMap.id U))
        collapse singleton weights)
      have constant : (FiberResolution (ContinuousMap.id U)).map collapse.op singleton = tuple :=
        Subtype.ext (funext fun index => tuple.property 0 index)
      rw [constant, Subsingleton.elim (stdSimplex.map _ weights)
        (stdSimplex.vertex (0 : Fin 1))] at move
      exact move.symm
  right_inv _ := rfl
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma
    (fun _ => (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)))
  continuous_invFun := continuous_quot_mk.comp (continuous_sigmaMk.comp
    (((continuous_pi fun _ => continuous_id).subtype_mk _).prodMk continuous_const))
abbrev RealizedIdentityResolution := p242_l15

end Laures.ABasicCourseInTopology.Chapter11
