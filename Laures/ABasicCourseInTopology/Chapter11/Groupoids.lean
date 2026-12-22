import Laures.ABasicCourseInTopology.Chapter11.Nerves
import Laures.ABasicCourseInTopology.Chapter06.Components
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite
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

end Laures.ABasicCourseInTopology.Chapter11
