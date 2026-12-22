import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter11

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

abbrev p290_l23 (V : Type*) [AddCommGroup V] [Module ℝ V] := Module.Dual ℝ V
abbrev Covector := @p290_l23

abbrev p291_l47 (A : V →ₗ[ℝ] W) := A.dualMap
abbrev Transpose := @p291_l47

theorem exercise_11_3 (A : V →ₗ[ℝ] W) :
    ∃ T : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ V, ∀ ω v, T ω v = ω (A v) :=
  ⟨A.dualMap, fun _ _ => rfl⟩
abbrev TransposeLinearity := @exercise_11_3

theorem proposition_11_4_a (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V) :
    (A.comp B).dualMap = B.dualMap.comp A.dualMap := (LinearMap.dualMap_comp_dualMap B A).symm
abbrev TransposeComposition := @proposition_11_4_a

theorem proposition_11_4_b (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (LinearMap.id : V →ₗ[ℝ] V).dualMap = LinearMap.id := LinearMap.dualMap_id
abbrev TransposeIdentity := @proposition_11_4_b

theorem proposition_11_4 (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V) :
    (A.comp B).dualMap = B.dualMap.comp A.dualMap ∧
    (LinearMap.id : V →ₗ[ℝ] V).dualMap = LinearMap.id :=
  ⟨proposition_11_4_a A B, proposition_11_4_b V⟩
abbrev DualMapLaws := @proposition_11_4

abbrev p292_l13 (V : Type*) [AddCommGroup V] [Module ℝ V] := Module.Dual.eval ℝ V
abbrev BidualEvaluation := @p292_l13

theorem exercise_11_7_a (v : V) : ∃ L : Module.Dual ℝ (Module.Dual ℝ V), ∀ ω, L ω = ω v :=
  ⟨Module.Dual.eval ℝ V v, fun _ => rfl⟩
abbrev EvaluationLinearInCovector := @exercise_11_7_a

theorem exercise_11_7_b (v w : V) (a b : ℝ) :
    p292_l13 V (a • v + b • w) = a • p292_l13 V v + b • p292_l13 V w := by
  rw [map_add, map_smul, map_smul]
abbrev EvaluationLinearInVector := @exercise_11_7_b

theorem proposition_11_8 (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Function.Bijective (Module.Dual.eval ℝ V) := Module.bijective_dual_eval ℝ V
abbrev FiniteBidualIsomorphism := @proposition_11_8

end Lee.IntroductionToSmoothManifolds.Chapter11
