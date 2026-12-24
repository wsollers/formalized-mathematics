import Wilansky.TopologyForAnalysis.Chapter12.GroupStructures
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Metrizable.CompletelyMetrizable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology
variable {G : Type*} [Group G]

abbrev p266_l33 := Circle
abbrev UnitCircleGroup := p266_l33 -- 266:32-34 =Circle
theorem example_12_1_9 : CompactSpace Circle ∧ IsTopologicalGroup Circle ∧ T2Space Circle :=
  ⟨inferInstance,inferInstance,inferInstance⟩
abbrev CompactCircleGroup := example_12_1_9 -- 266:33-35
abbrev p266_l36 (G : Type*) [Group G] := G →* Circle
abbrev Characters := p266_l36 -- 266:35-37 =MonoidHom
theorem p266_l38 (χ ψ : Characters G) (x : G) :
    (χ*ψ) x = χ x * ψ x ∧ χ⁻¹ x = χ x⁻¹ ∧ χ⁻¹ x = (χ x)⁻¹ ∧ (1 : Characters G) x = 1 :=
  ⟨rfl,(map_inv χ x).symm,rfl,rfl⟩
abbrev PointwiseCharacterGroupLaws := @p266_l38 -- 266:37-39
def p266_l40 (G : Type*) [Group G] [TopologicalSpace G] : Subgroup (Characters G) where
  carrier := {χ | Continuous χ}
  one_mem' := continuous_const
  mul_mem' := fun {χ ψ} first second =>
    (show Continuous χ from first).mul (show Continuous ψ from second)
  inv_mem' := fun {χ} regular => (show Continuous χ from regular).inv
abbrev CharacterGroup := p266_l40 -- 266:39-41

abbrev p266_l49 := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev RealSpecialLinearPlane := p266_l49 -- 266:48-51 =Matrix.SpecialLinearGroup
theorem p266_l51 : IsClosedEmbedding
    (fun A : RealSpecialLinearPlane => (A : Matrix (Fin 2) (Fin 2) ℝ)) :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val
abbrev DeterminantOneClosedCoordinates := p266_l51 -- 266:51-53 Matrix.SpecialLinearGroup.isClosedEmbedding_val
theorem p266_l53 : IsTopologicalGroup RealSpecialLinearPlane ∧
    LocallyCompactSpace RealSpecialLinearPlane := by
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact ⟨inferInstance,p266_l51.locallyCompactSpace⟩
abbrev LocallyCompactRealSpecialLinearGroup := p266_l53 -- 266:52-53

theorem p266_l53_complete : TopologicalSpace.IsCompletelyMetrizableSpace RealSpecialLinearPlane := by
  letI : TopologicalSpace.IsCompletelyMetrizableSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyMetrizableSpace (Fin 2 → Fin 2 → ℝ))
  exact p266_l51.IsCompletelyMetrizableSpace
abbrev RealSpecialLinearGroupCompletelyMetrizable := p266_l53_complete -- 266:52-53 Topology.IsClosedEmbedding.IsCompletelyMetrizableSpace

private def squaredSeparation (A B : RealSpecialLinearPlane) : ℝ :=
  ∑ i, ∑ j, ((A : Matrix (Fin 2) (Fin 2) ℝ) i j - (B : Matrix (Fin 2) (Fin 2) ℝ) i j)^2

theorem p266_l54 :
    ∃ x a : RealSpecialLinearPlane,
      squaredSeparation (a*x) (a*1) ≠ squaredSeparation x 1 ∧
      squaredSeparation (x*a) (1*a) ≠ squaredSeparation x 1 := by
  let shear : RealSpecialLinearPlane :=
    ⟨!![1, 1; 0, 1],by norm_num [Matrix.det_fin_two]⟩
  let dilation : RealSpecialLinearPlane :=
    ⟨!![2, 0; 0, 1/2],by norm_num [Matrix.det_fin_two]⟩
  exact ⟨shear,dilation,by
    norm_num [squaredSeparation,shear,dilation,Fin.sum_univ_two,Matrix.mul_apply,Matrix.one_apply]⟩
abbrev EuclideanMatrixSeparationIsNotTranslationInvariant := p266_l54 -- 266:53-54

theorem example_12_1_10 {A : Type*} [CommGroup A] (f : RealSpecialLinearPlane →* A)
    (matrix : RealSpecialLinearPlane) : f matrix = 1 := by
  apply Abelianization.commutator_subset_ker f
  rw [Matrix.SL2.commutator_eq_top (a := (2 : ℝ)) (by norm_num) (by norm_num)]
  trivial
abbrev TrivialAbelianImagesOfSpecialLinearPlane := @example_12_1_10 -- 266:54-267:31 Matrix.SL2.commutator_eq_top Abelianization.commutator_subset_ker

theorem p266_l42 : Subsingleton (CharacterGroup RealSpecialLinearPlane) := by
  refine ⟨fun χ ψ => Subtype.ext (MonoidHom.ext fun x => ?_)⟩
  exact (example_12_1_10 χ.val x).trans (example_12_1_10 ψ.val x).symm
abbrev SpecialLinearDualTrivial := p266_l42 -- 266:41-44

end Wilansky.TopologyForAnalysis.Chapter12
