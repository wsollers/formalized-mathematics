import Laures.ABasicCourseInTopology.Chapter11.Triangulation
import Laures.ABasicCourseInTopology.Chapter11.Exponential
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Adjunction.Limits

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Topology Chapter04
universe u
variable {X Y : SSet.{u}}

theorem p234_l36 (Y : SSet.{u}) (K : TopCat.{u}) [LocallyCompactSpace K] :
    Limits.PreservesColimitsOfSize.{u,u} SSet.toTop.{u} ∧
    Limits.PreservesColimitsOfSize.{u,u} (tensorRight Y) ∧
    Limits.PreservesColimitsOfSize.{u,u} (tensorRight K) := by
  letI : (tensorRight Y).IsLeftAdjoint :=
    (Adjunction.adjunctionOfEquivRight (F := tensorRight Y) (G_obj := MappingObject Y)
      (fun X Z => SimplicialCurrying X Y Z) (by
        intro smaller larger target pre pairing
        apply SSet.hom_ext
        intro degree
        refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
        change SSet.yonedaEquiv.symm simplex ▷ Y ≫ _ =
          SSet.yonedaEquiv.symm (pre.app degree simplex) ▷ Y ≫ pairing
        rw [← SSet.yonedaEquiv_symm_comp]
        rfl)).isLeftAdjoint
  letI : (tensorRight K).IsLeftAdjoint :=
    (Adjunction.adjunctionOfEquivRight (F := tensorRight K)
      (G_obj := fun Z => TopCat.of C(K,Z)) (fun X Z =>
        { toFun := fun pairing => TopCat.ofHom pairing.hom.curry
          invFun := fun family => TopCat.ofHom family.hom.uncurry
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) (fun _ _ _ _ _ => rfl)).isLeftAdjoint
  exact ⟨inferInstance, inferInstance, inferInstance⟩
abbrev PreserveSumsAndPushouts := p234_l36

abbrev p235_l04 (X : SSet.{u}) := CostructuredArrow SSet.stdSimplex X
abbrev SimplexIndex := p235_l04

abbrev p235_l08 (X : SSet.{u}) : Limits.IsColimit (Presheaf.tautologicalCocone'.{u} X) :=
  Presheaf.isColimitTautologicalCocone' X
abbrev ColimitOfRepresentables := p235_l08

-- The two families on the object summands agree by the identity triangles.
theorem p235_l13 (X Y : SSet.{u})
    (first second : ∀ object : SimplexIndex X, SSet.stdSimplex.obj object.left ⟶ Y)
    (compatible : ∀ {source target : SimplexIndex X} (arrow : source ⟶ target),
      SSet.stdSimplex.map arrow.left ≫ first target = second source) :
    ∃! descent : X ⟶ Y, ∀ object : SimplexIndex X,
      object.hom ≫ descent = first object ∧ object.hom ≫ descent = second object := by
  have agree (object) : first object = second object := by
    simpa using compatible (𝟙 object)
  let cocone : Limits.Cocone (CostructuredArrow.proj SSet.stdSimplex X ⋙ SSet.stdSimplex) :=
    { pt := Y
      ι := { app := first
             naturality := by
               intro source target arrow
               exact (compatible arrow).trans
                 ((agree source).symm.trans (Category.comp_id (first source)).symm) } }
  let universal := ColimitOfRepresentables X
  refine ⟨universal.desc cocone, fun object => ⟨universal.fac cocone object,
    (universal.fac cocone object).trans (agree object)⟩, ?_⟩
  exact fun descent factors => universal.uniq cocone descent (fun object => (factors object).1)
abbrev SimplexPushoutProperty := p235_l13

private lemma moveGrid {a b c d : SimplexCategory} (left : a ⟶ b) (right : c ⟶ d)
    (first : GeometricSimplex a.len) (second : GeometricSimplex c.len) :
    mapGlued (SSet.stdSimplex.map left ⊗ₘ SSet.stdSimplex.map right)
      ((TriangulateProduct.{u} a.len c.len).symm (first,second)) =
    (TriangulateProduct b.len d.len).symm
      (stdSimplex.map left.toOrderHom first, stdSimplex.map right.toOrderHom second) := by
  apply (TriangulateProduct _ _).injective
  rw [Homeomorph.apply_symm_apply]
  have natural (point : Glued (Grid.{u} a.len c.len)) :
      gridProjection b.len d.len
        (mapGlued (SSet.stdSimplex.map left ⊗ₘ SSet.stdSimplex.map right) point) =
      (stdSimplex.map left.toOrderHom (gridProjection a.len c.len point).1,
       stdSimplex.map right.toOrderHom (gridProjection a.len c.len point).2) := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree, pair⟩, weights⟩ := piece
      exact Prod.ext (stdSimplex.map_comp_apply (SSet.stdSimplex.asOrderHom pair.1)
        left.toOrderHom weights).symm (stdSimplex.map_comp_apply
        (SSet.stdSimplex.asOrderHom pair.2) right.toOrderHom weights).symm
  have projected : gridProjection a.len c.len
      ((TriangulateProduct.{u} a.len c.len).symm (first,second)) = (first,second) :=
    (TriangulateProduct a.len c.len).apply_symm_apply _
  exact (natural _).trans (by rw [projected])

def joinPieces (first : Pieces X) (second : Pieces Y) : Glued (X ⊗ Y) :=
  mapGlued (SSet.yonedaEquiv.symm first.1.2 ⊗ₘ SSet.yonedaEquiv.symm second.1.2)
    ((TriangulateProduct _ _).symm (first.2,second.2))

private lemma joinPieces_move {a b c d : SimplexCategory} (left : a ⟶ b) (right : c ⟶ d)
    (x : X.obj (op b)) (y : Y.obj (op d))
    (first : GeometricSimplex a.len) (second : GeometricSimplex c.len) :
    joinPieces (X := X) (Y := Y) ⟨⟨a, X.map left.op x⟩, first⟩
      ⟨⟨c, Y.map right.op y⟩, second⟩ =
    joinPieces ⟨⟨b, x⟩, stdSimplex.map left.toOrderHom first⟩
      ⟨⟨d, y⟩, stdSimplex.map right.toOrderHom second⟩ := by
  simp only [joinPieces, ← SSet.yonedaEquiv_symm_naturality_left, ← moveGrid left right]
  generalize (TriangulateProduct.{u} a.len c.len).symm (first,second) = point
  induction point using Quot.ind with | _ piece => rfl

def joinPoints : Glued X → Glued Y → Glued (X ⊗ Y) :=
  Quot.lift (fun first => Quot.lift (joinPieces first) (by
    intro source target related
    cases related with
    | @reindex smaller larger arrow simplex weights =>
      obtain ⟨⟨degree, label⟩, point⟩ := first
      have fixed : X.map (𝟙 degree).op label = label := X.map_id_apply (op degree) label
      refine (congrArg (fun replacement : X.obj (op degree) =>
        joinPieces (X := X) (Y := Y) ⟨⟨degree, replacement⟩, point⟩
          ⟨⟨smaller, Y.map arrow.op simplex⟩, weights⟩) fixed.symm).trans ?_
      simpa only [SimplexCategory.id_toOrderHom,
        OrderHom.id_coe, stdSimplex.map_id_apply] using
        joinPieces_move (X := X) (Y := Y) (𝟙 degree) arrow label simplex point weights)) (by
    intro source target related
    funext second
    induction second using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree, label⟩, point⟩ := piece
      cases related with
      | @reindex smaller larger arrow simplex weights =>
        have fixed : Y.map (𝟙 degree).op label = label := Y.map_id_apply (op degree) label
        refine (congrArg (fun replacement : Y.obj (op degree) =>
          joinPieces (X := X) (Y := Y) ⟨⟨smaller, X.map arrow.op simplex⟩, weights⟩
            ⟨⟨degree, replacement⟩, point⟩) fixed.symm).trans ?_
        simpa only [SimplexCategory.id_toOrderHom,
          OrderHom.id_coe, stdSimplex.map_id_apply] using
          joinPieces_move (X := X) (Y := Y) arrow (𝟙 degree) simplex label weights point)

def splitPoints (X Y : SSet.{u}) : C(Glued (X ⊗ Y), Glued X × Glued Y) :=
  (mapGlued (fst X Y)).prodMk (mapGlued (snd X Y))

lemma splitJoin (first : Glued X) (second : Glued Y) :
    splitPoints X Y (joinPoints first second) = (first,second) := by
  induction first using Quot.ind with
  | _ left =>
    induction second using Quot.ind with
    | _ right =>
      obtain ⟨⟨a,x⟩,s⟩ := left
      obtain ⟨⟨b,y⟩,t⟩ := right
      have factors (point : Glued (Grid.{u} a.len b.len)) :
          splitPoints X Y (mapGlued (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) point) =
          (chart x (gridProjection _ _ point).1, chart y (gridProjection _ _ point).2) := by
        induction point using Quot.ind with
        | _ piece =>
          obtain ⟨⟨degree,pair⟩,weights⟩ := piece
          exact Prod.ext (chart_reindex (SSet.stdSimplex.objEquiv pair.1) x weights)
            (chart_reindex (SSet.stdSimplex.objEquiv pair.2) y weights)
      have projected : gridProjection _ _ ((TriangulateProduct.{u} a.len b.len).symm (s,t)) =
          (s,t) := (TriangulateProduct _ _).apply_symm_apply _
      exact (factors _).trans (by rw [projected]; rfl)

lemma joinSplit (point : Glued (X ⊗ Y)) :
    joinPoints (splitPoints X Y point).1 (splitPoints X Y point).2 = point := by
  induction point using Quot.ind with
  | _ piece =>
    obtain ⟨⟨degree,pair⟩,weights⟩ := piece
    let identity := SSet.stdSimplex.objEquiv.{u}.symm (𝟙 degree)
    have diagonal : (TriangulateProduct.{u} degree.len degree.len).symm (weights,weights) =
        chart (X := Grid degree.len degree.len) (identity,identity) weights :=
      (TriangulateProduct _ _).symm_apply_eq.mpr
        (Prod.ext (stdSimplex.map_id_apply weights).symm (stdSimplex.map_id_apply weights).symm)
    change joinPieces (X := X) (Y := Y) ⟨⟨degree,pair.1⟩,weights⟩
      ⟨⟨degree,pair.2⟩,weights⟩ = _
    simp only [joinPieces, diagonal]
    change chart (X := X ⊗ Y) (X.map (𝟙 (op degree)) pair.1,
      Y.map (𝟙 (op degree)) pair.2) weights = _
    rw [X.map_id, Y.map_id]; rfl

private lemma continuousOnPiecesProduct {K Z : Type*} [TopologicalSpace K] [LocallyCompactSpace K]
    [TopologicalSpace Z] (function : Glued X × K → Z)
    (charts : ∀ (degree : SimplexCategory) (label : X.obj (op degree)),
      Continuous (fun pair : GeometricSimplex degree.len × K => function (chart label pair.1,pair.2))) :
    Continuous function := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_left
  let exchange : Pieces X × K ≃ₜ Σ label : Σ degree, X.obj (op degree),
      GeometricSimplex label.1.len × K := Homeomorph.sigmaProdDistrib
  rw [exchange.symm.isQuotientMap.continuous_iff]
  exact continuous_sigma (fun label => charts label.1 label.2)

-- Test against a locally compact parameter before lifting either quotient.
-- This avoids asserting that two arbitrary quotient maps multiply.
theorem p235_l14 (X Y : SSet.{u}) :
    Continuous (fun point : KProd (Glued X) (Glued Y) =>
      joinPoints (firstK point) (secondK point)) := by
  apply (ProbeContinuity _).mpr
  intro K _ _ probe
  have first := firstContinuous.comp probe.continuous
  have second := secondContinuous.comp probe.continuous
  have left : Continuous (fun pair : Glued X × K =>
      joinPoints pair.1 (secondK (probe pair.2))) := by
    apply continuousOnPiecesProduct
    intro degree x
    have right : Continuous (fun pair : Glued Y × GeometricSimplex degree.len =>
        joinPoints (chart x pair.2) pair.1) := by
      apply continuousOnPiecesProduct
      intro other y
      exact (mapGlued (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)).continuous.comp
        ((TriangulateProduct degree.len other.len).symm.continuous.comp continuous_swap)
    exact right.comp ((second.comp continuous_snd).prodMk continuous_fst)
  exact left.comp (first.prodMk continuous_id)
abbrev GeneratedProductDescent := p235_l14

def theorem_11_2_8 (X Y : SSet.{u}) :
    Glued (X ⊗ Y) ≃ₜ KProd (Glued X) (Glued Y) where
  toFun point := intoK (splitPoints X Y point)
  invFun point := joinPoints (firstK point) (secondK point)
  left_inv := joinSplit
  right_inv point := forgetK.injective (splitJoin _ _)
  continuous_toFun := by
    letI : LocalGeneration (SSet.toTop.obj (X ⊗ Y)) := RealizationLocallyGenerated _
    letI : LocalGeneration (Glued (X ⊗ Y)) :=
      theorem_4_5_5_a (gluedHomeomorph (X ⊗ Y)).symm.isQuotientMap
    exact liftK (splitPoints X Y).continuous
  continuous_invFun := GeneratedProductDescent X Y
abbrev RealizationProduct := theorem_11_2_8

end Laures.ABasicCourseInTopology.Chapter11
