import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.InnerProductSpace.Symmetric

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev p175_l15 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E
abbrev MetricAutomorphism := @p175_l15

abbrev p175_l19 (A : E →ₗ[ℝ] E) := A.IsSymmetric
abbrev SymmetricOperator := @p175_l19

theorem p175_l22_add {A B : E →ₗ[ℝ] E} (ha : A.IsSymmetric) (hb : B.IsSymmetric) :
    (A + B).IsSymmetric := ha.add hb
abbrev SumIsSymmetric := @p175_l22_add

theorem p175_l22_sub {A B : E →ₗ[ℝ] E} (ha : A.IsSymmetric) (hb : B.IsSymmetric) :
    (A - B).IsSymmetric := ha.sub hb
abbrev DifferenceIsSymmetric := @p175_l22_sub

theorem proposition_2_1_series {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (A : R) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • A ^ n) (NormedSpace.exp A) :=
  NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
abbrev ExponentialSeries := @proposition_2_1_series

theorem proposition_2_1_product {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R] {A B : R}
    (h : Commute A B) : NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute h
abbrev CommutingExponential := @proposition_2_1_product

end Lang.IntroductionToDifferentiableManifolds.Chapter07
