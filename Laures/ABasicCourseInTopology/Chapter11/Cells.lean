import Laures.ABasicCourseInTopology.Chapter11.Faces
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite SSet.relativeCellComplexOfMono
universe u

abbrev emptyInclusion (X : SSet.{u}) := (SSet.Subcomplex.ι ⊥ : _ ⟶ X)
abbrev exercise_11_2_175_skeleton (X : SSet.{u}) (n : ℕ) := X.skeleton (n + 1)
abbrev SkeletonThrough := exercise_11_2_175_skeleton

theorem absoluteStage (X : SSet.{u}) (n : ℕ) :
    SSet.skeletonOfMono (emptyInclusion X) n = X.skeleton n := by
  simp [SSet.skeletonOfMono, emptyInclusion]

def exercise_11_2_175_index (X : SSet.{u}) (n : ℕ) :
    Cell (emptyInclusion X) n ≃ X.nonDegenerate n where
  toFun cell := ⟨cell.simplex, cell.nonDegenerate⟩
  invFun simplex := ⟨simplex.val, simplex.property, by simp [emptyInclusion]⟩
  left_inv _ := rfl
  right_inv _ := rfl
abbrev AttachingLabels := exercise_11_2_175_index

theorem exercise_11_2_175_pushout (X : SSet.{u}) (n : ℕ) :
    IsPushout (t (emptyInclusion X) n) (l (emptyInclusion X) n)
      (r (emptyInclusion X) n) (b (emptyInclusion X) n) :=
  isPushout _ _
abbrev SkeletalPushout := exercise_11_2_175_pushout

def gluedSimplex (n : ℕ) : Glued (Δ[n] : SSet.{u}) ≃ₜ GeometricSimplex n where
  toFun := barycentricProjection n
  invFun := chart (X := Δ[n]) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  left_inv point := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree, simplex⟩, weights⟩ := piece
      have reindexed := (chart_reindex (X := Δ[n]) (SSet.stdSimplex.objEquiv simplex)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) weights).symm
      rw [SSet.stdSimplex.map_objEquiv_symm, Quiver.Hom.unop_op, Category.comp_id,
        Equiv.symm_apply_apply] at reindexed
      exact reindexed
  right_inv weights := stdSimplex.map_id_apply weights
  continuous_toFun := (barycentricProjection n).continuous
  continuous_invFun := (chart _).continuous

theorem attachingPair (n : ℕ) (point : SSet.toTop.obj (∂Δ[n] : SSet.{u})) :
    gluedSimplex n ((gluedHomeomorph _).symm (SSet.toTop.map ∂Δ[n].ι point)) =
      (RealizedBoundary n point).val := by
  have natural := ConcreteCategory.congr_hom (comparison.inv.naturality ∂Δ[n].ι) point
  exact congrArg (gluedSimplex n) natural

theorem exercise_11_2_175_cells (X : SSet.{u}) (n : ℕ) :
    IsPushout (SSet.toTop.map (t (emptyInclusion X) n))
      (SSet.toTop.map (l (emptyInclusion X) n))
      (SSet.toTop.map (r (emptyInclusion X) n))
      (SSet.toTop.map (b (emptyInclusion X) n)) ∧
    Limits.PreservesColimitsOfShape (Discrete (X.nonDegenerate n)) SSet.toTop.{u} ∧
    ∀ point : SSet.toTop.obj (∂Δ[n] : SSet.{u}),
      gluedSimplex n ((gluedHomeomorph _).symm (SSet.toTop.map ∂Δ[n].ι point)) =
        (RealizedBoundary n point).val :=
  ⟨(SkeletalPushout X n).map SSet.toTop, inferInstance, attachingPair n⟩
abbrev RealizedCellAttachments := exercise_11_2_175_cells

theorem p233_l09 (X : SSet.{u}) :
    (⨆ n, SkeletonThrough X n) = ⊤ ∧
    Nonempty ((SSet.relativeCellComplex X).Cells ≃ X.N) := by
  refine ⟨?_, ⟨SSet.relativeCellComplexCellsEquiv (X := X)⟩⟩
  apply top_unique
  rw [← X.iSup_skeleton]
  exact iSup_le (fun n => le_iSup_of_le n (X.skeleton.monotone (Nat.le_succ n)))
abbrev ExhaustionBySimplicialCells := p233_l09

end Laures.ABasicCourseInTopology.Chapter11
