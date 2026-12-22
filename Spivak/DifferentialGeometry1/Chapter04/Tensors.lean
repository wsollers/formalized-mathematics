import Spivak.DifferentialGeometry1.Chapter04.Duals
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter04
open Module
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] {k : ℕ}

/-- Covariant tensors as real multilinear functions on vectors. -/
abbrev p130_l33 (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] := MultilinearMap ℝ (fun _ : Fin k => V) ℝ
abbrev Covariant := @p130_l33

/-- Apply the same linear map to every argument. -/
def p131_l03 (f : V →ₗ[ℝ] W) (T : Covariant k W) : Covariant k V := T.compLinearMap (fun _ => f)
abbrev Pullback := @p131_l03

/-- Component formula for a pullback. -/
theorem p131_l05 (f : V →ₗ[ℝ] W) (T : Covariant k W) (v : Fin k → V) : Pullback f T v = T (f ∘ v) := rfl
abbrev PullbackEvaluation := @p131_l05

/-- Composition of tensor pullbacks, including order zero. -/
theorem p131_l05_comp (f : V →ₗ[ℝ] W) (g : U →ₗ[ℝ] V) (T : Covariant k W) :
    Pullback (f.comp g) T = Pullback g (Pullback f T) := by
  apply MultilinearMap.ext
  intro v
  rfl
abbrev TensorPullbackComposition := @p131_l05_comp

/-- A contravariant tensor accepts covectors. -/
abbrev p135_l07 (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] := Covariant k (RealDual V)
abbrev Contravariant := @p135_l07

/-- A mixed tensor with one vector argument and one covector argument. -/
abbrev p136_l03 (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] RealDual (RealDual V)
abbrev MixedOne := @p136_l03

/-- Turn an endomorphism into a mixed tensor by evaluation. -/
def p136_l12 (S : V →ₗ[ℝ] V) : MixedOne V := (Dual.eval ℝ V).comp S
abbrev EndomorphismTensor := @p136_l12

/-- Evaluate the tensor associated with an endomorphism. -/
theorem p136_l15 (S : V →ₗ[ℝ] V) (v : V) (a : RealDual V) : EndomorphismTensor S v a = a (S v) := rfl
abbrev MixedEvaluation := @p136_l15

/-- The mixed identity tensor is the canonical evaluation pairing. -/
theorem p139_l24 (v : V) (a : RealDual V) : EndomorphismTensor LinearMap.id v a = a v := rfl
abbrev IdentityTensor := @p139_l24

/-- The trace in either of two bases is the same scalar. -/
theorem p140_l11 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι ℝ V) (c : Basis κ ℝ V) (T : V →ₗ[ℝ] V) :
    (LinearMap.toMatrix b b T).trace = (LinearMap.toMatrix c c T).trace :=
  (LinearMap.trace_eq_matrix_trace ℝ b T).symm.trans (LinearMap.trace_eq_matrix_trace ℝ c T)
abbrev ContractionIndependent := @p140_l11

end Spivak.DifferentialGeometry1.Chapter04
