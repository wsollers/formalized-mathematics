import Zorich.MathematicalAnalysis2.Chapter10.OperatorGeometricSeries
import Zorich.MathematicalAnalysis2.Chapter10.PerturbedInverseFactorization
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.Module

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- With B = A⁻¹ the nth term is ΔⁿB, where Δ = −Bh.
def inverseSeriesTerm (B : Y →L[K] X) (h : X →L[K] Y) (n : ℕ) : Y →L[K] X :=
  ((-(B.comp h)) ^ n).comp B

theorem inverseSeriesTerm_eq (B : Y →L[K] X) (h : X →L[K] Y) (n : ℕ) :
    inverseSeriesTerm B h n = (-1 : K) ^ n • (((B.comp h) ^ n).comp B) := by
  have sign : (-(B.comp h)) ^ n = (-1 : K) ^ n • ((B.comp h) ^ n) := by
    rw [← smul_pow, neg_one_smul]
  rw [inverseSeriesTerm, sign]
  rfl

-- PDF 84:48–53. Multiply the sum in (10.35) on the right by A⁻¹
-- and identify the resulting operator by the factorization (10.34).
theorem formula_10_36 [CompleteSpace X] {A : X →L[K] Y}
    (member : A ∈ invertibleOperators K X Y) (h : X →L[K] Y)
    (small : ‖h‖ < ‖operatorInverse A‖⁻¹) :
    A + h ∈ invertibleOperators K X Y ∧
      HasSum (inverseSeriesTerm (operatorInverse A) h) (operatorInverse (A + h)) := by
  letI := completeOperatorSpace K X
  let B := operatorInverse A
  let Δ := -(B.comp h)
  obtain ⟨bound, strict⟩ := proposition_10_3_2_operator_norm ⟨A, member⟩ h small
  obtain ⟨absolute, invertible, series⟩ := formula_10_35 Δ bound strict
  have factor : 1 + B.comp h ∈ invertibleOperators K X X := by
    simpa only [Δ, sub_neg_eq_add] using invertible
  obtain ⟨perturbed, inverse⟩ := formula_10_34 member h factor
  have expansion : HasSum (fun n : ℕ => Δ ^ n) (operatorInverse (1 + B.comp h)) := by
    have converges : Summable (fun n : ℕ => Δ ^ n) := absolute.of_norm
    rw [show 1 + B.comp h = 1 - Δ by simp only [Δ, sub_neg_eq_add], series]
    exact converges.hasSum
  let composeRight := (ContinuousLinearMap.compL K Y X X).flip B
  rw [inverse]
  exact ⟨perturbed, expansion.mapL composeRight⟩

abbrev SeriesForPerturbedInverse := @formula_10_36

end
end Zorich.MathematicalAnalysis2.Chapter10
