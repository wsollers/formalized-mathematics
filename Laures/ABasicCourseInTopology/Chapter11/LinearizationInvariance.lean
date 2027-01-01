import Laures.ABasicCourseInTopology.Chapter11.Linearization
import Laures.ABasicCourseInTopology.Chapter11.Products
import Laures.ABasicCourseInTopology.Chapter11.MovingBasepoint

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Topology
open scoped unitInterval ContinuousMap
universe u
variable {K L : SSet.{u}} {X Y : TopCat.{u}}

def segmentPoint (time : I) : GeometricSimplex 1 :=
  ⟨![1 - (time : ℝ), time], by
    refine ⟨fun index => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases index
    · exact sub_nonneg.mpr time.2.2
    · exact time.2.1⟩

lemma segmentContinuous : Continuous segmentPoint := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro index
  fin_cases index
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

def wholeSegment : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)

-- The realized simplex coordinate runs through the interval.
def crossSegment (K : SSet.{u}) : C(Glued K × I, Glued (K ⊗ Δ[1])) where
  toFun pair := joinPoints pair.1 (chart wholeSegment (segmentPoint pair.2))
  continuous_toFun := by
    apply continuousOnPiecesProduct
    intro degree label
    exact (mapGlued (SSet.yonedaEquiv.symm label ⊗ₘ
      SSet.yonedaEquiv.symm (wholeSegment.{u}))).continuous.comp
        ((TriangulateProduct degree.len 1).symm.continuous.comp
          (continuous_fst.prodMk (segmentContinuous.comp continuous_snd)))

lemma mapGluedComp {M : SSet.{u}} (first : K ⟶ L) (second : L ⟶ M) (point : Glued K) :
    mapGlued (first ≫ second) point = mapGlued second (mapGlued first point) := by
  induction point using Quot.ind with | _ piece => rfl

lemma mapGluedId (point : Glued K) : mapGlued (𝟙 K) point = point := by
  induction point using Quot.ind with | _ piece => rfl

lemma collapseWeights {n : ℕ} (labels : Fin (n + 1) → Fin 2) (vertex : Fin 2)
    (constant : ∀ entry, labels entry = vertex) (weights : GeometricSimplex n) (index : Fin 2) :
    (stdSimplex.map labels weights : Fin 2 → ℝ) index = if index = vertex then 1 else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp only [constant]
  by_cases same : index = vertex
  · subst same
    simp
  · simp [same, Ne.symm same]

lemma crossEnd (vertex : Fin 2) (time : I)
    (corner : ∀ index : Fin 2, (segmentPoint time : Fin 2 → ℝ) index = if index = vertex then 1 else 0)
    (inclusion : K ⟶ K ⊗ Δ[1]) (first : inclusion ≫ fst K Δ[1] = 𝟙 K)
    (second : ∀ (degree : SimplexCategory) (label : K.obj (op degree)) (index : Fin (degree.len + 1)),
      SSet.stdSimplex.asOrderHom (n := 1) (m := op degree) ((inclusion ≫ snd K Δ[1]).app _ label) index = vertex)
    (point : Glued K) : crossSegment K (point,time) = mapGlued inclusion point := by
  have split : splitPoints K Δ[1] (mapGlued inclusion point) =
      (point, chart wholeSegment (segmentPoint time)) := by
    refine Prod.ext ?_ ?_
    · exact (mapGluedComp inclusion (fst K Δ[1]) point).symm.trans (by rw [first, mapGluedId])
    · refine (mapGluedComp inclusion (snd K Δ[1]) point).symm.trans ?_
      induction point using Quot.ind with
      | _ piece =>
        obtain ⟨⟨degree,label⟩,weights⟩ := piece
        have constant := second degree label
        change chart ((inclusion ≫ snd K Δ[1]).app _ label) weights = _
        generalize (inclusion ≫ snd K Δ[1]).app _ label = simplex at constant ⊢
        have moved := chart_reindex (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.objEquiv simplex)
          wholeSegment weights
        have whole : (Δ[1] : SSet.{u}).map (SSet.stdSimplex.objEquiv simplex).op wholeSegment =
            simplex := (congrArg SSet.stdSimplex.objEquiv.symm
              (Category.comp_id (SSet.stdSimplex.objEquiv simplex))).trans
            (Equiv.symm_apply_apply _ _)
        rw [whole] at moved
        refine moved.trans (congrArg (chart wholeSegment) ?_)
        refine Subtype.ext (funext fun index => ?_)
        exact (collapseWeights _ vertex constant weights index).trans (corner index).symm
  have joined := joinSplit (mapGlued inclusion point)
  rw [split] at joined
  exact joined

lemma crossStart (point : Glued K) : crossSegment K (point,0) = mapGlued SSet.ι₀ point :=
  crossEnd 0 0 (by intro index; change ![_, _] index = _; fin_cases index <;> simp) _ rfl
    (fun _ _ _ => rfl) point

lemma crossStop (point : Glued K) : crossSegment K (point,1) = mapGlued SSet.ι₁ point :=
  crossEnd 1 1 (by intro index; change ![_, _] index = _; fin_cases index <;> simp) _ rfl
    (fun _ _ _ => rfl) point

lemma realizeMap (transformation : K ⟶ L) (point : Glued K) :
    (SSet.toTop.map transformation).hom (gluedHomeomorph K point) =
      gluedHomeomorph L (mapGlued transformation point) :=
  (congrArg (fun map => map.hom point) (comparison.hom.naturality transformation)).symm

-- A homotopy indexed by the simplicial interval becomes an ordinary homotopy.
def realizeHomotopy (homotopy : K ⊗ Δ[1] ⟶ L) :
    ContinuousMap.Homotopy (SSet.toTop.map (SSet.ι₀ ≫ homotopy)).hom
      (SSet.toTop.map (SSet.ι₁ ≫ homotopy)).hom where
  toFun pair := gluedHomeomorph L (mapGlued homotopy
    (crossSegment K ((gluedHomeomorph K).symm pair.2, pair.1)))
  continuous_toFun := (gluedHomeomorph L).continuous.comp ((mapGlued homotopy).continuous.comp
    ((crossSegment K).continuous.comp
      (((gluedHomeomorph K).symm.continuous.comp continuous_snd).prodMk continuous_fst)))
  map_zero_left point := by
    obtain ⟨point, rfl⟩ := (gluedHomeomorph K).surjective point
    rw [Homeomorph.symm_apply_apply, crossStart, ← mapGluedComp]
    exact (realizeMap _ _).symm
  map_one_left point := by
    obtain ⟨point, rfl⟩ := (gluedHomeomorph K).surjective point
    rw [Homeomorph.symm_apply_apply, crossStop, ← mapGluedComp]
    exact (realizeMap _ _).symm

-- An edge of the segment reads off a time on every geometric simplex.
def height {degree : SimplexCategory} (edge : (Δ[1] : SSet.{u}).obj (op degree)) :
    C(GeometricSimplex degree.len, I) where
  toFun weights :=
    ⟨(stdSimplex.map (SSet.stdSimplex.asOrderHom edge) weights : Fin 2 → ℝ) 1,
      (stdSimplex.map (SSet.stdSimplex.asOrderHom edge) weights).2.1 1,
      stdSimplex.le_one _ _⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_apply 1).comp (continuous_subtype_val.comp (stdSimplex.continuous_map _))) _

def slideSimplex (homotopy : C(X × I, Y)) {degree : SimplexCategory}
    (edge : (Δ[1] : SSet.{u}).obj (op degree))
    (simplex : (SingularFunctor.obj X).obj (op degree)) :
    (SingularFunctor.obj Y).obj (op degree) :=
  (TopCat.toSSetObjEquiv Y _).symm
    (homotopy.comp ((TopCat.toSSetObjEquiv X _ simplex).prodMk (height edge)))

lemma heightRestrict {source target : SimplexCategory}
    (arrow : source ⟶ target) (edge : (Δ[1] : SSet.{u}).obj (op target)) :
    height ((Δ[1] : SSet.{u}).map arrow.op edge) =
      (height edge).comp ⟨_, stdSimplex.continuous_map arrow.toOrderHom⟩ := by
  ext weights
  exact congrArg (fun point : GeometricSimplex 1 => (point : Fin 2 → ℝ) 1)
    (stdSimplex.map_comp_apply arrow.toOrderHom (SSet.stdSimplex.asOrderHom edge) weights).symm

lemma slideRestrict (homotopy : C(X × I, Y)) {source target : SimplexCategory}
    (arrow : source ⟶ target) (edge : (Δ[1] : SSet.{u}).obj (op target))
    (simplex : (SingularFunctor.obj X).obj (op target)) :
    (SingularFunctor.obj Y).map arrow.op (slideSimplex homotopy edge simplex) =
      slideSimplex homotopy ((Δ[1] : SSet.{u}).map arrow.op edge)
        ((SingularFunctor.obj X).map arrow.op simplex) := by
  have moved (path : C(GeometricSimplex target.len, Y)) :
      (SingularFunctor.obj Y).map arrow.op ((TopCat.toSSetObjEquiv Y (op target)).symm path) =
        (TopCat.toSSetObjEquiv Y (op source)).symm
          (path.comp ⟨_, stdSimplex.continuous_map arrow.toOrderHom⟩) := rfl
  have restricted : TopCat.toSSetObjEquiv X (op source)
      ((SingularFunctor.obj X).map arrow.op simplex) =
        (TopCat.toSSetObjEquiv X (op target) simplex).comp
          ⟨_, stdSimplex.continuous_map arrow.toOrderHom⟩ := rfl
  rw [slideSimplex, moved, slideSimplex, restricted, heightRestrict]
  rfl

-- The prism operator is additive in the chain and natural in the edge.
def slideChains (homotopy : C(X × I, Y)) :
    underlyingSet (LinearizedSingular.obj X) ⊗ Δ[1] ⟶
      underlyingSet (LinearizedSingular.obj Y) where
  app degree := ↾fun pair => FreeAbelianGroup.map (slideSimplex homotopy pair.2) pair.1
  naturality source target arrow := by
    refine ConcreteCategory.hom_ext _ _ fun pair => ?_
    obtain ⟨chain,edge⟩ := pair
    change FreeAbelianGroup.map _ (FreeAbelianGroup.map _ chain) =
      FreeAbelianGroup.map _ (FreeAbelianGroup.map _ chain)
    rw [← FreeAbelianGroup.map_comp_apply, ← FreeAbelianGroup.map_comp_apply]
    congr 2
    funext simplex
    exact (slideRestrict homotopy arrow.unop edge simplex).symm

def linearizeMap (function : X ⟶ Y) :
    underlyingSet (LinearizedSingular.obj X) ⟶ underlyingSet (LinearizedSingular.obj Y) :=
  Functor.whiskerRight (LinearizedSingular.map function) (forget AddCommGrpCat)

def realizeLinear (function : X ⟶ Y) : C(RealizedLinearization X, RealizedLinearization Y) :=
  (SSet.toTop.map (linearizeMap function)).hom

lemma slideEnd (homotopy : C(X × I, Y)) (time : I) (function : X ⟶ Y)
    (agrees : ∀ point, homotopy (point,time) = function.hom point)
    {degree : SimplexCategory} (edge : (Δ[1] : SSet.{u}).obj (op degree))
    (level : ∀ weights, height edge weights = time) :
    slideSimplex homotopy edge = (SingularFunctor.map function).app (op degree) := by
  funext simplex
  apply (TopCat.toSSetObjEquiv Y _).injective
  ext weights
  change homotopy (_, height edge weights) = _
  rw [level, agrees]
  rfl

lemma heightConstant {degree : SimplexCategory} (edge : (Δ[1] : SSet.{u}).obj (op degree))
    (vertex : Fin 2) (constant : ∀ entry, SSet.stdSimplex.asOrderHom edge entry = vertex)
    (weights : GeometricSimplex degree.len) :
    (height edge weights : ℝ) = if 1 = vertex then 1 else 0 :=
  collapseWeights _ vertex constant weights 1

theorem linearHomotopic (first second : X ⟶ Y) (related : first.hom.Homotopic second.hom) :
    (realizeLinear first).Homotopic (realizeLinear second) := by
  obtain ⟨homotopy⟩ := related
  let swapped : C(X × I, Y) := homotopy.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩
  have start : SSet.ι₀ ≫ slideChains swapped = linearizeMap first := by
    apply SSet.hom_ext
    intro degree
    refine ConcreteCategory.hom_ext _ _ fun chain => ?_
    change FreeAbelianGroup.map (slideSimplex swapped _) chain = FreeAbelianGroup.map _ chain
    congr 2
    exact slideEnd swapped 0 first homotopy.apply_zero _ fun weights =>
      Subtype.ext ((heightConstant _ 0 (fun _ => rfl) weights).trans (by simp))
  have stop : SSet.ι₁ ≫ slideChains swapped = linearizeMap second := by
    apply SSet.hom_ext
    intro degree
    refine ConcreteCategory.hom_ext _ _ fun chain => ?_
    change FreeAbelianGroup.map (slideSimplex swapped _) chain = FreeAbelianGroup.map _ chain
    congr 2
    exact slideEnd swapped 1 second homotopy.apply_one _ fun weights =>
      Subtype.ext ((heightConstant _ 1 (fun _ => rfl) weights).trans (by simp))
  have moved := realizeHomotopy (slideChains swapped)
  rw [start, stop] at moved
  exact ⟨moved⟩

lemma realizeComp {Z : TopCat.{u}} (first : X ⟶ Y) (second : Y ⟶ Z) :
    realizeLinear (first ≫ second) = (realizeLinear second).comp (realizeLinear first) := by
  have factors : linearizeMap (first ≫ second) = linearizeMap first ≫ linearizeMap second := by
    simp only [linearizeMap, Functor.map_comp, Functor.whiskerRight_comp]
    rfl
  rw [realizeLinear, factors, SSet.toTop.map_comp]
  rfl

lemma realizeId : realizeLinear (𝟙 X) = .id _ := by
  have same : linearizeMap (𝟙 X) = 𝟙 _ := by
    simp only [linearizeMap, CategoryTheory.Functor.map_id, Functor.whiskerRight_id']
    rfl
  rw [realizeLinear, same, CategoryTheory.Functor.map_id]
  rfl

def linearEquivalence (equivalence : X ≃ₕ Y) :
    RealizedLinearization X ≃ₕ RealizedLinearization Y where
  toFun := realizeLinear (TopCat.ofHom equivalence.toFun)
  invFun := realizeLinear (TopCat.ofHom equivalence.invFun)
  left_inv := by
    rw [← realizeComp, ← realizeId]
    exact linearHomotopic _ _ equivalence.left_inv
  right_inv := by
    rw [← realizeComp, ← realizeId]
    exact linearHomotopic _ _ equivalence.right_inv

theorem p239_l20 (equivalence : X ≃ₕ Y) :
    WeakEquivalence (realizeLinear (TopCat.ofHom equivalence.toFun)) :=
  HomotopyEquivalenceIsWeak (linearEquivalence equivalence)
abbrev LinearizationHomotopyInvariant := @p239_l20

end Laures.ABasicCourseInTopology.Chapter11
