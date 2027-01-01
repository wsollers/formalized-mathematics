import Laures.ABasicCourseInTopology.Chapter11.Comparison
import Laures.ABasicCourseInTopology.Chapter06.Homotopy

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite
open scoped unitInterval ContinuousMap
universe u

variable (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z]

abbrev p237_l19 (n : ℕ) :
    SingularFunctor.obj (TopCat.of C(Y,Z)) _⦋n⦌ ≃ C(GeometricSimplex n, C(Y,Z)) :=
  SingularSimplexCoordinates _ n
abbrev MappingSpaceSimplex := p237_l19

def p237_l22 [LocallyCompactSpace Y] (n : ℕ) :
    SingularFunctor.obj (TopCat.of C(Y,Z)) _⦋n⦌ ≃ C(GeometricSimplex n × Y, Z) :=
  (MappingSpaceSimplex Y Z n).trans (Homeomorph.curry.symm.toEquiv)
abbrev LocallyCompactParameters := p237_l22

private def restrictFamily {source target : SimplexCategory} (arrow : source ⟶ target)
    (family : C(GeometricSimplex target.len × Y, Z)) : C(GeometricSimplex source.len × Y, Z) :=
  family.comp (ContinuousMap.prodMap ⟨_, stdSimplex.continuous_map arrow.toOrderHom⟩
    (ContinuousMap.id Y))

private lemma restrictFamily_comp {source middle target : SimplexCategory}
    (first : source ⟶ middle) (second : middle ⟶ target)
    (family : C(GeometricSimplex target.len × Y, Z)) :
    restrictFamily Y Z (first ≫ second) family =
      restrictFamily Y Z first (restrictFamily Y Z second family) := by
  refine ContinuousMap.ext fun pair => ?_
  exact congrArg (fun weights => family (weights, pair.2))
    (stdSimplex.map_comp_apply first.toOrderHom second.toOrderHom pair.1).symm

def p237_l25 : SSet.{u} where
  obj degree := C(GeometricSimplex degree.unop.len × Y, Z)
  map restriction := ↾(restrictFamily Y Z restriction.unop)
  map_id degree := by
    refine ConcreteCategory.hom_ext _ _ fun family => ContinuousMap.ext fun pair => ?_
    exact congrArg (fun weights => family (weights, pair.2)) (stdSimplex.map_id_apply pair.1)
  map_comp first second := by
    exact ConcreteCategory.hom_ext _ _ (restrictFamily_comp Y Z second.unop first.unop)
abbrev ParameterizedMappingSet := p237_l25

-- The comparison is between simplicial sets because of Errata Laures-043.
def p237_l31_corrected [LocallyCompactSpace Y] :
    SingularFunctor.obj (TopCat.of C(Y,Z)) ≅ ParameterizedMappingSet Y Z :=
  NatIso.ofComponents (fun degree => (LocallyCompactParameters Y Z degree.unop.len).toIso)
    (fun {_ _} _ => ConcreteCategory.hom_ext _ _ fun _ => ContinuousMap.ext fun _ => rfl)
abbrev SingularCompactOpenComparison := p237_l31_corrected

theorem p237_l31_counterexample :
    ¬ Nonempty (C(Unit, Chapter03.SineSpace) ≃ₕ
      Glued (ParameterizedMappingSet Unit Chapter03.SineSpace)) := by
  rintro ⟨equivalence⟩
  let pointMaps : Chapter03.SineSpace ≃ₜ C(Unit, Chapter03.SineSpace) :=
    Homeomorph.continuousMapOfUnique
  exact SineNotRealizableUpToHomotopy _ ⟨pointMaps.toHomotopyEquiv.trans equivalence⟩
abbrev RealizingMappingSetsChangesSpaces := p237_l31_counterexample

def p237_l33_maps : ParameterizedMappingSet Y Z _⦋0⦌ ≃ C(Y,Z) where
  toFun family := family.comp ⟨fun point => (default,point), continuous_const.prodMk continuous_id⟩
  invFun map := map.comp ⟨Prod.snd,continuous_snd⟩
  left_inv family := by
    change C(GeometricSimplex 0 × Y, Z) at family
    refine ContinuousMap.ext fun pair => ?_
    exact congrArg (fun weights => family (weights, pair.2))
      (Subsingleton.elim (default : GeometricSimplex 0) pair.1)
  right_inv _ := rfl
abbrev MappingVertices := p237_l33_maps

def p237_l33_homotopies : ParameterizedMappingSet Y Z _⦋1⦌ ≃ Chapter06.CylinderMap Y Z :=
  (stdSimplexHomeomorphUnitInterval.prodCongr (.refl Y)).continuousMapCongr (.refl Z)
abbrev MappingEdges := p237_l33_homotopies

theorem p237_l34 (first last : C(Y,Z)) :
    first.Homotopic last ↔ ∃ edge : ParameterizedMappingSet Y Z _⦋1⦌,
      MappingVertices Y Z ((ParameterizedMappingSet Y Z).δ 1 edge) = first ∧
      MappingVertices Y Z ((ParameterizedMappingSet Y Z).δ 0 edge) = last := by
  have endpoint (edge : ParameterizedMappingSet Y Z _⦋1⦌) (index : Fin 2) (point : Y) :
      MappingVertices Y Z ((ParameterizedMappingSet Y Z).δ index edge) point =
      MappingEdges Y Z edge
        (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (index.succAbove 0)), point) := by
    change C(GeometricSimplex 1 × Y, Z) at edge
    change edge (stdSimplex.map (SimplexCategory.δ index).toOrderHom
      (default : GeometricSimplex 0), point) =
        edge (stdSimplexHomeomorphUnitInterval.symm
          (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (index.succAbove 0))), point)
    simp only [Homeomorph.symm_apply_apply, Subsingleton.elim (default : GeometricSimplex 0)
      (stdSimplex.vertex 0), stdSimplex.map_vertex] <;> rfl
  rw [Chapter06.CylinderEndpointTest]
  constructor
  · rintro ⟨cylinder, start, finish⟩
    refine ⟨(MappingEdges Y Z).symm cylinder, ?_, ?_⟩
    · ext point; rw [endpoint, Equiv.apply_symm_apply]; exact start point
    · ext point; rw [endpoint, Equiv.apply_symm_apply]; exact finish point
  · rintro ⟨edge, rfl, rfl⟩
    exact ⟨MappingEdges Y Z edge, fun point => (endpoint edge 1 point).symm,
      fun point => (endpoint edge 0 point).symm⟩
abbrev EdgesWithFixedEndpoints := p237_l34

end Laures.ABasicCourseInTopology.Chapter11
