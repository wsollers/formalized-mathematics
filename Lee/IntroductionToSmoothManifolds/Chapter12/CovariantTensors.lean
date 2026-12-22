import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter12

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev p323_l25 (k : ℕ) (U : Fin k → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (W : Type*) [AddCommGroup W] [Module ℝ W] := MultilinearMap ℝ U W
abbrev MultilinearFunctions := @p323_l25

theorem example_12_2 (ω η : Module.Dual ℝ V) :
    (∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ v w, B v w = ω v * η w) ∧
    ∀ a b c d : ℝ,
      (LinearMap.fst ℝ ℝ ℝ).smulRight (LinearMap.snd ℝ ℝ ℝ) (a, b) (c, d) = a * d :=
  ⟨⟨ω.smulRight η, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
abbrev CovectorTensorProduct := @example_12_2

abbrev p329_l57 (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  MultilinearMap ℝ (fun _ : Fin k => V) ℝ
abbrev CovariantTensor := @p329_l57

theorem p329_l28 {k : ℕ} (ω : Fin k → Module.Dual ℝ V) :
    ∃ T : p329_l57 k V, ∀ v, T v = ∏ i, ω i (v i) :=
  ⟨(MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap ω, fun _ => rfl⟩
abbrev SimpleTensorEvaluation := @p329_l28

end Lee.IntroductionToSmoothManifolds.Chapter12
