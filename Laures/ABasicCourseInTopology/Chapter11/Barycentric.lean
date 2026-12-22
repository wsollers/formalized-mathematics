import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.AffineSpace.Independent

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite
universe u

abbrev definition_11_2_1 (n : ℕ) := ↥(stdSimplex ℝ (Fin (n + 1)))
abbrev GeometricSimplex := definition_11_2_1

theorem p230_l29 (n : ℕ) :
    IsCompact (stdSimplex ℝ (Fin (n + 1))) ∧ Convex ℝ (stdSimplex ℝ (Fin (n + 1))) :=
  ⟨isCompact_stdSimplex _ _, convex_stdSimplex _ _⟩
abbrev CompactConvexSimplex := p230_l29

theorem p230_l31 (n : ℕ) :
    convexHull ℝ (Set.range fun index : Fin (n + 1) => Pi.single index (1 : ℝ)) =
      stdSimplex ℝ (Fin (n + 1)) ∧
    (stdSimplex.barycenter : GeometricSimplex n).val =
      ((n : ℝ) + 1)⁻¹ • ∑ index : Fin (n + 1), Pi.single index (1 : ℝ) := by
  refine ⟨convexHull_rangle_single_eq_stdSimplex _ _, ?_⟩
  funext coordinate
  simp [Pi.single_apply, Finset.sum_apply]
abbrev HullAndCentroid := p230_l31

theorem figure_11_1 (n : ℕ) :
    AffineIndependent ℝ (fun index : Fin (n + 1) => Pi.single index (1 : ℝ)) ∧
    convexHull ℝ (Set.range fun index : Fin (n + 1) => Pi.single index (1 : ℝ)) =
      stdSimplex ℝ (Fin (n + 1)) := by
  refine ⟨?_, (HullAndCentroid n).1⟩
  have vertices : ⇑(Pi.basisFun ℝ (Fin (n + 1))) =
      (fun index => Pi.single index (1 : ℝ)) := funext fun i => Pi.basisFun_apply _ _ i
  rw [← vertices]
  exact (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.affineIndependent
abbrev IndependentSimplexVertices := figure_11_1

theorem p230_l37 {n k : ℕ} (images : Fin (n + 1) → Fin k → ℝ) :
    ∃! extension : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ),
      (∀ vertex, extension (Pi.single vertex 1) = images vertex) ∧
      Continuous (fun point : GeometricSimplex n => extension point.val) := by
  let basis := Pi.basisFun ℝ (Fin (n + 1))
  refine ⟨basis.constr ℝ images, ⟨fun vertex => ?_,
    (basis.constr ℝ images).continuous_of_finiteDimensional.comp continuous_subtype_val⟩, ?_⟩
  · simpa [basis] using basis.constr_basis ℝ images vertex
  · intro candidate conditions
    apply basis.ext
    intro vertex
    rw [basis.constr_basis]
    simpa [basis] using conditions.1 vertex
abbrev LinearExtensionOnVertices := @p230_l37

theorem p231_l04 {m n : ℕ} (arrow : ⦋m⦌ ⟶ ⦋n⦌) :
    Continuous (stdSimplex.map (S := ℝ) arrow.toOrderHom) ∧
    ∀ vertex, stdSimplex.map (S := ℝ) arrow.toOrderHom (stdSimplex.vertex vertex) =
      stdSimplex.vertex (arrow.toOrderHom vertex) :=
  ⟨stdSimplex.continuous_map _, stdSimplex.map_vertex _⟩
abbrev ContinuousVertexPushforward := @p231_l04

abbrev remark_11_2_2 : CosimplicialObject TopCat.{0} := SimplexCategory.toTop₀
abbrev GeometricSimplexDiagram := remark_11_2_2
abbrev definition_11_2_3 (X : TopCat.{u}) (n : ℕ) :
    TopCat.toSSet.obj X _⦋n⦌ ≃ C(GeometricSimplex n, X) := X.toSSetObjEquiv _
abbrev SingularSimplexCoordinates := definition_11_2_3
abbrev p231_l24 := TopCat.toSSet.{u}
abbrev SingularFunctor := p231_l24

abbrev example_11_2_5 (n : ℕ) : ↥(SSet.toTop.obj (Δ[n] : SSet.{u})) ≃ₜ GeometricSimplex n :=
  SimplexCategory.toTopHomeo ⦋n⦌
abbrev RealizedRepresentable := example_11_2_5

theorem p232_l12 {n degree : ℕ} (simplex : (Δ[n] _⦋degree⦌ : Type u)) :
    simplex ∈ (Δ[n] : SSet.{u}).nonDegenerate degree ↔ StrictMono simplex :=
  SSet.stdSimplex.mem_nonDegenerate_iff_strictMono simplex
abbrev NondegenerateFaces := @p232_l12

abbrev p232_l14 := SSet.toTop.{u}
abbrev RealizationFunctor := p232_l14
abbrev theorem_11_2_6 : RealizationFunctor.{u} ⊣ SingularFunctor.{u} := sSetTopAdj
abbrev RealizationSingularAdjunction := theorem_11_2_6

end Laures.ABasicCourseInTopology.Chapter11
