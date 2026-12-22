import Laures.ABasicCourseInTopology.Chapter04.Generated
import Laures.ABasicCourseInTopology.Chapter11.Barycentric
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite Topology
universe u v

abbrev Pieces (X : SSet.{u}) := Σ label : Σ degree, X.obj (op degree),
  GeometricSimplex label.1.len

inductive Identification (X : SSet.{u}) : Pieces X → Pieces X → Prop where
  | reindex {source target : SimplexCategory} (arrow : source ⟶ target)
      (simplex : X.obj (op target)) (point : GeometricSimplex source.len) :
      Identification X ⟨⟨source, X.map arrow.op simplex⟩, point⟩
        ⟨⟨target, simplex⟩, stdSimplex.map arrow.toOrderHom point⟩

abbrev definition_11_2_4 (X : SSet.{u}) := Quot (Identification X)
abbrev Glued := definition_11_2_4

variable {X Y : SSet.{u}} {Z : Type v} [TopologicalSpace Z]

def chart {degree : SimplexCategory} (simplex : X.obj (op degree)) :
    C(GeometricSimplex degree.len, Glued X) :=
  ⟨fun point => Quot.mk _ ⟨⟨degree, simplex⟩, point⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

lemma chart_reindex {source target : SimplexCategory} (arrow : source ⟶ target)
    (simplex : X.obj (op target)) (point : GeometricSimplex source.len) :
    chart (X.map arrow.op simplex) point = chart simplex (stdSimplex.map arrow.toOrderHom point) :=
  Quot.sound (Identification.reindex (X := X) arrow simplex point)

theorem p233_l06 (function : Glued X → Z) :
    Continuous function ↔ ∀ (degree : SimplexCategory) (simplex : X.obj (op degree)),
      Continuous (function ∘ chart simplex) := by
  rw [(isQuotientMap_quot_mk (r := Identification X)).continuous_iff, continuous_sigma_iff]
  exact ⟨fun continuousOnPieces degree simplex => continuousOnPieces ⟨degree, simplex⟩,
    fun continuousOnCharts label => continuousOnCharts label.1 label.2⟩
abbrev ContinuousOnSimplices := @p233_l06

def mapGlued (transformation : X ⟶ Y) : C(Glued X, Glued Y) where
  toFun := Quot.lift (fun piece : Pieces X =>
    chart (transformation.app _ piece.1.2) piece.2) (by
      intro left right related
      cases related with
      | reindex arrow simplex point =>
        dsimp
        rw [transformation.naturality_apply arrow.op simplex]
        exact chart_reindex arrow _ point)
  continuous_toFun := (p233_l06 _).mpr (fun _ simplex =>
    (chart (transformation.app _ simplex)).continuous)

def gluing : SSet.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Glued X)
  map transformation := TopCat.ofHom (mapGlued transformation)
  map_id X := by
    ext point
    change Glued X at point
    induction point using Quot.ind with | _ piece => rfl
  map_comp := by
    intro X Y Z first second
    ext point
    change Glued X at point
    induction point using Quot.ind with | _ piece => rfl

def glueSingular {space : TopCat.{u}} (family : X ⟶ SingularFunctor.obj space) :
    C(Glued X, space) where
  toFun := Quot.lift (fun piece : Pieces X =>
    space.toSSetObjEquiv _ (family.app _ piece.1.2) piece.2) (by
      intro left right related
      cases related with
      | reindex arrow simplex point =>
        dsimp
        rw [family.naturality_apply arrow.op simplex] <;> rfl)
  continuous_toFun := (p233_l06 _).mpr (fun _ simplex =>
    (space.toSSetObjEquiv _ (family.app _ simplex)).continuous)

def restrictToCharts {space : TopCat.{u}} (function : gluing.obj X ⟶ space) :
    X ⟶ SingularFunctor.obj space where
  app degree := ↾fun simplex => (space.toSSetObjEquiv degree).symm
    (function.hom.comp (chart simplex))
  naturality source target restriction := by
    refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
    apply (space.toSSetObjEquiv target).injective
    ext point
    exact congrArg function (chart_reindex restriction.unop simplex point)

def p232_l24 (X : SSet.{u}) (space : TopCat.{u}) :
    (gluing.obj X ⟶ space) ≃ (X ⟶ SingularFunctor.obj space) where
  toFun := restrictToCharts
  invFun family := TopCat.ofHom (glueSingular family)
  left_inv function := by
    ext point
    change Glued X at point
    induction point using Quot.ind with | _ piece => rfl
  right_inv family := by
    apply SSet.hom_ext
    intro degree
    refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
    apply (space.toSSetObjEquiv degree).injective
    ext point; rfl
abbrev RestrictionAndGluing := p232_l24

def gluingAdjunction : gluing.{u} ⊣ SingularFunctor.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := p232_l24
    homEquiv_naturality_left_symm := by
      intro X Y space transformation family
      ext point
      change Glued X at point
      induction point using Quot.ind with | _ piece => rfl
    homEquiv_naturality_right := by
      intro X source target first second
      apply SSet.hom_ext
      intro degree
      refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
      apply (target.toSSetObjEquiv degree).injective
      ext point; rfl }

def comparison : gluing.{u} ≅ SSet.toTop.{u} :=
  Adjunction.leftAdjointUniq gluingAdjunction sSetTopAdj

def gluedHomeomorph (X : SSet.{u}) : Glued X ≃ₜ SSet.toTop.obj X :=
  TopCat.homeoOfIso (comparison.app X)

abbrev CellPieces (X : SSet.{u}) := Σ cell : X.N, GeometricSimplex cell.dim

def assemble (piece : CellPieces X) : Glued X := chart piece.1.simplex piece.2

theorem p232_l10 (X : SSet.{u}) : IsQuotientMap (assemble (X := X)) := by
  refine ⟨?_, ?_⟩
  · apply isCoinducing_iff.mpr
    intro openSet
    symm
    constructor
    · exact fun opened => opened.preimage (continuous_sigma_iff.mpr
        (fun cell => (chart cell.simplex).continuous))
    · intro onCells
      apply (isQuotientMap_quot_mk (r := Identification X)).isCoinducing.isOpen_preimage.mp
      rw [isOpen_sigma_iff]
      rintro ⟨⟨degree⟩, simplex⟩
      obtain ⟨dimension, arrow, _, representative, rfl⟩ := X.exists_nonDegenerate simplex
      have openPreimage := (isOpen_sigma_iff.mp onCells
        (SSet.N.mk _ representative.property)).preimage (stdSimplex.continuous_map
          (S := ℝ) arrow.toOrderHom)
      change IsOpen ((chart (X.map arrow.op representative.val)) ⁻¹' openSet)
      have factor : ⇑(chart (X.map arrow.op representative.val)) =
          chart representative.val ∘ stdSimplex.map arrow.toOrderHom :=
        funext (chart_reindex arrow _)
      rw [factor]
      exact openPreimage
  · intro point
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨⟨degree⟩, simplex⟩, weights⟩ := piece
      obtain ⟨dimension, arrow, _, representative, rfl⟩ := X.exists_nonDegenerate simplex
      exact ⟨⟨SSet.N.mk _ representative.property, stdSimplex.map arrow.toOrderHom weights⟩,
        (chart_reindex arrow _ weights).symm⟩
abbrev QuotientOfNondegenerateCells := p232_l10

theorem remark_11_2_7 (X : SSet.{u}) : Chapter04.LocalGeneration (SSet.toTop.obj X) := by
  letI : LocallyCompactSpace (Pieces X) := by
    constructor
    rintro ⟨label, point⟩ neighborhood member
    let cells := fun index : Σ degree, X.obj (op degree) => GeometricSimplex index.1.len
    let includePiece : GeometricSimplex label.1.len → Pieces X := @Sigma.mk _ cells label
    have inclusionContinuous : Continuous includePiece := continuous_sigmaMk (σ := cells) (i := label)
    have inclusionOpen : IsOpenMap includePiece := isOpenMap_sigmaMk (σ := cells) (i := label)
    have preimage : includePiece ⁻¹' neighborhood ∈ 𝓝 point := inclusionContinuous.continuousAt member
    obtain ⟨compact, near, inside, isCompact⟩ := local_compact_nhds preimage
    exact ⟨includePiece '' compact, inclusionOpen.image_mem_nhds near,
      Set.image_subset_iff.mpr inside, isCompact.image inclusionContinuous⟩
  letI : Chapter04.LocalGeneration (Pieces X) := Chapter04.examples_4_5_2_local
  letI : Chapter04.LocalGeneration (Glued X) :=
    Chapter04.theorem_4_5_5_a isQuotientMap_quot_mk
  exact Chapter04.theorem_4_5_5_a (gluedHomeomorph X).isQuotientMap
abbrev RealizationLocallyGenerated := remark_11_2_7

theorem compactGlued (X : SSet.{u}) [X.Finite] : CompactSpace (Glued X) :=
  (p232_l10 X).surjective.compactSpace (p232_l10 X).continuous

end Laures.ABasicCourseInTopology.Chapter11
