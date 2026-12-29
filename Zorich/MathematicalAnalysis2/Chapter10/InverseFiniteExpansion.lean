import Zorich.MathematicalAnalysis2.Chapter10.OperatorInverseDifferential
import Mathlib.Analysis.Asymptotics.Lemmas

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set Asymptotics

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {A : X →L[K] Y}

-- Stop the geometric expansion (10.36) after finitely many terms.
-- For C = (A+h)⁻¹, the identity C = B − BhC supplies both the
-- remainder and a bound on C without summing an infinite series.
private theorem perturbationStep (member : A ∈ invertibleOperators K X Y)
    {h : X →L[K] Y} (near : A + h ∈ invertibleOperators K X Y) :
    let B := operatorInverse A
    let C := operatorInverse (A + h)
    C = B + (-(B.comp h)).comp C := by
  let C := operatorInverse (A + h)
  ext y
  have fixed : A (C y) + h (C y) = y := (operatorInverse_spec near).2 y
  have identity := congrArg (operatorInverse A) fixed
  rw [map_add, (operatorInverse_spec member).1] at identity
  rw [← eq_sub_iff_add_eq, sub_eq_add_neg] at identity
  exact identity

private theorem finiteInverseRemainder (member : A ∈ invertibleOperators K X Y)
    {h : X →L[K] Y} (near : A + h ∈ invertibleOperators K X Y) (n : ℕ) :
    let B := operatorInverse A
    let C := operatorInverse (A + h)
    C - ∑ j ∈ Finset.range n, inverseSeriesTerm B h j =
      ((-(B.comp h)) ^ n).comp C := by
  let B := operatorInverse A
  let C := operatorInverse (A + h)
  let Δ := -(B.comp h)
  dsimp only
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
    rfl
  | succ n previous =>
    rw [Finset.sum_range_succ, ← sub_sub, previous, inverseSeriesTerm, pow_succ]
    change (Δ ^ n).comp C - (Δ ^ n).comp B = (Δ ^ n * Δ).comp C
    have step : C - B = Δ.comp C := sub_eq_iff_eq_add'.mpr (perturbationStep member near)
    rw [← ContinuousLinearMap.comp_sub, step]
    rfl

-- The same estimate works at any interior point of the inversion
-- domain. Completeness in §10.3 ensures all its points are interior.
theorem finiteInverseExpansion (inside : A ∈ interior (invertibleOperators K X Y)) (n : ℕ) :
    (fun h => operatorInverse (A + h) -
      ∑ j ∈ Finset.range (n + 1), inverseSeriesTerm (operatorInverse A) h j) =o[𝓝 0]
        (fun h => ‖h‖ ^ n) := by
  let B := operatorInverse A
  have member := interior_subset inside
  have shift : Tendsto (fun h => A + h) (𝓝 0) (𝓝 A) := by
    simpa using (show Tendsto (fun h => h) (𝓝 (0 : X →L[K] Y)) (𝓝 0) from tendsto_id).const_add A
  have small : Tendsto (fun h : X →L[K] Y => ‖B‖ * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun h => h) (𝓝 (0 : X →L[K] Y)) (𝓝 0) from tendsto_id).norm.const_mul ‖B‖
  apply IsBigO.trans_isLittleO _ (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self n))
  apply IsBigO.of_bound (‖B‖ ^ (n + 1) * (2 * ‖B‖))
  filter_upwards [shift.eventually (mem_interior_iff_mem_nhds.mp inside),
    small.eventually (gt_mem_nhds one_half_pos)] with h near bound
  let C := operatorInverse (A + h)
  let Δ := -(B.comp h)
  have first : ‖Δ‖ ≤ ‖B‖ * ‖h‖ := by rw [norm_neg]; exact compositionNormBound _ _
  have controlled : ‖C‖ ≤ 2 * ‖B‖ := by
    have inequality : ‖C‖ ≤ ‖B‖ + (1 / 2) * ‖C‖ := calc
      ‖C‖ = ‖B + Δ.comp C‖ := congrArg norm (perturbationStep member near)
      _ ≤ ‖B‖ + ‖Δ.comp C‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right ((compositionNormBound Δ C).trans
        (mul_le_mul_of_nonneg_right (first.trans bound.le) (norm_nonneg _))) _
    linarith
  rw [finiteInverseRemainder member near, Real.norm_of_nonneg (by positivity)]
  apply (compositionNormBound (Δ ^ (n + 1)) C).trans
  apply (mul_le_mul (operatorPowerBound Δ first _) controlled (norm_nonneg _) (by positivity)).trans_eq
  rw [mul_pow, mul_right_comm]

end
end Zorich.MathematicalAnalysis2.Chapter10
