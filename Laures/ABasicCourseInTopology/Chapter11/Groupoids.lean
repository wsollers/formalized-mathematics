import Laures.ABasicCourseInTopology.Chapter11.Classifying
import Laures.ABasicCourseInTopology.Chapter06.Components
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite
open scoped unitInterval ContinuousMap
universe u

variable {G : Type u} [Groupoid.{u} G]

def objectClasses (G : Type u) [Groupoid.{u} G] : Setoid G where
  r source target := Nonempty (source ≅ target)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨iso⟩ => ⟨iso.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

def classLabel : Glued (nerve G) → Quotient (objectClasses G) :=
  Quot.lift (fun piece => Quotient.mk _ (piece.1.2.obj 0)) (by
    intro left right related
    cases related with
    | reindex arrow diagram point =>
      exact Quotient.sound ⟨(asIso (diagram.map (homOfLE (Fin.zero_le
        (arrow.toOrderHom 0))))).symm⟩)

def objectPoint (object : G) : Glued (nerve G) :=
  chart (X := nerve G) (ComposableArrows.mk₀ object) (stdSimplex.vertex 0)

private lemma labelConstant {first second : Glued (nerve G)} (path : Joined first second) :
    classLabel first = classLabel second := by
  letI : TopologicalSpace (Quotient (objectClasses G)) := ⊥
  letI : DiscreteTopology (Quotient (objectClasses G)) := ⟨rfl⟩
  have continuousLabel : Continuous (classLabel (G := G)) :=
    (ContinuousOnSimplices _).mpr (fun _ diagram =>
      continuous_const (y := Quotient.mk (objectClasses G) (diagram.obj 0)))
  exact Chapter06.p113_l26 ⟨classLabel, continuousLabel⟩ path

private lemma vertexPoint {degree : SimplexCategory} (diagram : (nerve G).obj (op degree))
    (vertex : Fin (degree.len + 1)) :
    objectPoint (diagram.obj vertex) = chart (X := nerve G) diagram (stdSimplex.vertex vertex) := by
  let index := SimplexCategory.const ⦋0⦌ degree vertex
  have equality : (nerve G).map index.op diagram = ComposableArrows.mk₀ (diagram.obj vertex) :=
    ComposableArrows.ext₀ rfl
  have reindex := chart_reindex (X := nerve G) index diagram (stdSimplex.vertex 0)
  rw [equality, stdSimplex.map_vertex] at reindex
  exact reindex

private lemma chartJoined {degree : SimplexCategory} (diagram : (nerve G).obj (op degree))
    (first second : GeometricSimplex degree.len) :
    Joined (chart (X := nerve G) diagram first) (chart (X := nerve G) diagram second) := by
  obtain ⟨path⟩ := PathConnectedSpace.joined first second
  exact ⟨path.map (chart (X := nerve G) diagram).continuous⟩

def p241_l07 (G : Type u) [Groupoid.{u} G] :
    ZerothHomotopy (Glued (nerve G)) ≃ Quotient (objectClasses G) where
  toFun := ZerothHomotopy.lift classLabel (fun _ _ path => labelConstant ⟨path⟩)
  invFun := Quotient.lift (fun object => ZerothHomotopy.mk (objectPoint object)) (by
    rintro first second ⟨iso⟩
    apply Quotient.sound
    let edge : (nerve G) _⦋1⦌ := ComposableArrows.mk₁ iso.hom
    have initial : objectPoint first = _ := vertexPoint edge 0
    have final : objectPoint second = _ := vertexPoint edge 1
    rw [initial, final]
    exact chartJoined edge _ _)
  left_inv component := by
    obtain ⟨point,rfl⟩ := ZerothHomotopy.mk_surjective component
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram⟩,weights⟩ := piece
      apply Quotient.sound
      change Joined (objectPoint (diagram.obj 0)) (chart (X := nerve G) diagram weights)
      rw [vertexPoint diagram 0]
      exact chartJoined diagram _ _
  right_inv label := by induction label using Quotient.ind with | _ object => rfl
abbrev GroupoidComponents := p241_l07

abbrev IsomorphicTo (base : G) : ObjectProperty G := fun object => Nonempty (base ≅ object)

def p241_l11 (base : G) : SingleObj (Aut base) ≌ (IsomorphicTo base).FullSubcategory := by
  let center : (IsomorphicTo base).FullSubcategory := ⟨base, ⟨Iso.refl base⟩⟩
  let inclusion : SingleObj (Aut base) ⥤ (IsomorphicTo base).FullSubcategory :=
    { obj := fun _ => center
      map := fun iso => ObjectProperty.homMk iso.hom
      map_id := by intro; rfl
      map_comp := by intros; rfl }
  letI : inclusion.Full := ⟨by
    intro source target arrow
    exact ⟨asIso arrow.hom, rfl⟩⟩
  letI : inclusion.Faithful := ⟨by
    intro source target first second equal
    exact Iso.ext (congrArg (fun arrow : center ⟶ center => arrow.hom) equal)⟩
  letI : inclusion.EssSurj := ⟨by
    rintro ⟨object, ⟨iso⟩⟩
    exact ⟨SingleObj.star _, ⟨ObjectProperty.isoMk (IsomorphicTo base) iso⟩⟩⟩
  letI : inclusion.IsEquivalence := {}
  exact inclusion.asEquivalence
abbrev VertexAutomorphismCategory := @p241_l11

section Components

variable (rep : Quotient (objectClasses G) → G)
  (represents : ∀ c, Quotient.mk (objectClasses G) (rep c) = c)

private abbrev componentSpaces (c : Quotient (objectClasses G)) :=
  Glued (nerve (IsomorphicTo (rep c)).FullSubcategory)

-- Every vertex belongs to the class of vertex zero, even when a face omits zero.
private def componentDiagram {degree : SimplexCategory} (diagram : (nerve G).obj (op degree))
    (c : Quotient (objectClasses G)) (label : Quotient.mk (objectClasses G) (diagram.obj 0) = c) :
    (nerve (IsomorphicTo (rep c)).FullSubcategory).obj (op degree) :=
  (IsomorphicTo (rep c)).lift diagram fun i => by
    have same : Quotient.mk (objectClasses G) (diagram.obj 0) =
        Quotient.mk (objectClasses G) (diagram.obj i) :=
      Quotient.sound ⟨asIso (diagram.map (homOfLE (Fin.zero_le i)))⟩
    exact Quotient.exact ((represents c).trans (label.symm.trans same))

private def componentPoint {degree : SimplexCategory} (diagram : (nerve G).obj (op degree))
    (weights : GeometricSimplex degree.len) : Σ c, componentSpaces rep c :=
  let c := Quotient.mk (objectClasses G) (diagram.obj 0)
  ⟨c, chart (X := nerve (IsomorphicTo (rep c)).FullSubcategory)
    (componentDiagram rep represents diagram c rfl) weights⟩

private lemma componentPoint_at {degree : SimplexCategory} (diagram : (nerve G).obj (op degree))
    (weights : GeometricSimplex degree.len) (c : Quotient (objectClasses G))
    (label : Quotient.mk (objectClasses G) (diagram.obj 0) = c) :
    componentPoint rep represents diagram weights =
      ⟨c, chart (X := nerve (IsomorphicTo (rep c)).FullSubcategory)
        (componentDiagram rep represents diagram c label) weights⟩ := by
  subst c
  rfl

private def splitComponents : Glued (nerve G) → Σ c, componentSpaces rep c :=
  Quot.lift (fun piece : Pieces (nerve G) =>
    componentPoint rep represents piece.1.2 piece.2) (by
      intro left right related
      cases related with
      | reindex arrow diagram weights =>
        let c := Quotient.mk (objectClasses G) (diagram.obj 0)
        have label : Quotient.mk (objectClasses G) (diagram.obj (arrow.toOrderHom 0)) = c :=
          Quotient.sound ⟨(asIso (diagram.map (homOfLE (Fin.zero_le (arrow.toOrderHom 0))))).symm⟩
        refine (componentPoint_at rep represents ((nerve G).map arrow.op diagram)
          weights c label).trans ?_
        exact congrArg (@Sigma.mk _ (componentSpaces rep) c)
          (chart_reindex (X := nerve (IsomorphicTo (rep c)).FullSubcategory) arrow
            (componentDiagram rep represents diagram c rfl) weights))

private def componentSum : Glued (nerve G) ≃ₜ (Σ c, componentSpaces rep c) where
  toFun := splitComponents rep represents
  invFun point := mapGlued (nerveMap (IsomorphicTo (rep point.1)).ι) point.2
  left_inv point := by
    induction point using Quot.ind with | _ piece => rfl
  right_inv := by
    rintro ⟨c,point⟩
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram⟩,weights⟩ := piece
      have same : Quotient.mk (objectClasses G) (rep c) =
          Quotient.mk (objectClasses G) (diagram.obj 0).obj :=
        Quotient.sound (diagram.obj 0).property
      exact componentPoint_at rep represents
        ((nerveMap (IsomorphicTo (rep c)).ι).app (op degree) diagram) weights c
        (same.symm.trans (represents c))
  continuous_toFun := by
    apply (ContinuousOnSimplices _).mpr
    intro degree diagram
    let c := Quotient.mk (objectClasses G) (diagram.obj 0)
    exact (continuous_sigmaMk («σ» := componentSpaces rep) (i := c)).comp
      (chart (X := nerve (IsomorphicTo (rep c)).FullSubcategory)
        (componentDiagram rep represents diagram c rfl)).continuous
  continuous_invFun := continuous_sigma fun c =>
    (mapGlued (nerveMap (IsomorphicTo (rep c)).ι)).continuous

end Components

section Sums

variable {J : Type u} {X Y : J → Type u} [∀ j, TopologicalSpace (X j)]
  [∀ j, TopologicalSpace (Y j)]

private def sumMap (f : ∀ j, C(X j,Y j)) : C((Σ j, X j), (Σ j, Y j)) where
  toFun point := ⟨point.1, f point.1 point.2⟩
  continuous_toFun := continuous_sigma fun j =>
    (continuous_sigmaMk («σ» := Y) (i := j)).comp (f j).continuous

private lemma sumInverse (f : ∀ j, C(X j,Y j)) (g : ∀ j, C(Y j,X j))
    (inverse : ∀ j, ((g j).comp (f j)).Homotopic (ContinuousMap.id (X j))) :
    ((sumMap g).comp (sumMap f)).Homotopic (ContinuousMap.id _) := by
  let H := fun j => Classical.choice (inverse j)
  refine ⟨{ toFun := fun pair => ⟨pair.2.1, H pair.2.1 (pair.1,pair.2.2)⟩
            continuous_toFun := ?_
            map_zero_left := fun point => congrArg (@Sigma.mk J X point.1)
              ((H point.1).map_zero_left point.2)
            map_one_left := fun point => congrArg (@Sigma.mk J X point.1)
              ((H point.1).map_one_left point.2) }⟩
  let exchange : I × (Σ j, X j) ≃ₜ (Σ j, X j × I) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  rw [exchange.symm.isQuotientMap.continuous_iff]
  exact continuous_sigma fun j => (continuous_sigmaMk («σ» := X) (i := j)).comp
    ((H j).toContinuousMap.continuous.comp continuous_swap)

private def sumEquivalence (e : ∀ j, X j ≃ₕ Y j) : (Σ j, X j) ≃ₕ (Σ j, Y j) where
  toFun := sumMap fun j => (e j).toFun
  invFun := sumMap fun j => (e j).invFun
  left_inv := sumInverse (fun j => (e j).toFun) (fun j => (e j).invFun) (fun j => (e j).left_inv)
  right_inv := sumInverse (fun j => (e j).invFun) (fun j => (e j).toFun) (fun j => (e j).right_inv)

end Sums

-- SingleObj has its object in Type 0. Raising it to the arrow universe changes no simplex.
private def smallNerve (C : Type) [Category.{u} C] : nerve (AsSmall.{u} C) ≅ nerve C :=
  NatIso.ofComponents (fun _ => Equiv.toIso {
    toFun := fun diagram => diagram ⋙ AsSmall.down
    invFun := fun diagram => diagram ⋙ AsSmall.up
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }) (fun {_ _} _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def p241_l12 (rep : Quotient (objectClasses G) → G)
    (represents : ∀ c, Quotient.mk (objectClasses G) (rep c) = c) :
    Glued (nerve G) ≃ₕ (Σ c, Glued (nerve (SingleObj (Aut (rep c))))) := by
  refine (componentSum rep represents).toHomotopyEquiv.trans (sumEquivalence ?_)
  intro c
  let lift : (IsomorphicTo (rep c)).FullSubcategory ≌ AsSmall.{u} (SingleObj (Aut (rep c))) :=
    (VertexAutomorphismCategory (rep c)).symm.trans AsSmall.equiv
  exact (EquivalenceOfClassifyingSpaces lift).trans
    (TopCat.homeoOfIso (gluing.mapIso (smallNerve (SingleObj (Aut (rep c)))))).toHomotopyEquiv
abbrev GroupoidClassifyingSum := @p241_l12

end Laures.ABasicCourseInTopology.Chapter11
