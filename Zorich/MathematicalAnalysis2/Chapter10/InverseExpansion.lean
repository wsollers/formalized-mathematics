import Zorich.MathematicalAnalysis2.Chapter10.InverseOperatorSeries
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 85:3–13. Extract two factors of ‖Bh‖ from the terms of degree
-- at least two, then sum the geometric majorant for the remaining powers.
theorem inverseSeriesTailBound (B : Y →L[K] X) (h : X →L[K] Y)
    {q : ℝ} (bound : ‖B‖ * ‖h‖ ≤ q) (small : q < 1) :
    ‖∑' n : ℕ, inverseSeriesTerm B h (n + 2)‖ ≤ ‖B‖ ^ 3 / (1 - q) * ‖h‖ ^ 2 := by
  let Δ := -(B.comp h)
  have first : ‖Δ‖ ≤ ‖B‖ * ‖h‖ := by
    rw [norm_neg]
    exact compositionNormBound _ _
  have geometric := hasSum_geometric_of_lt_one ((norm_nonneg Δ).trans (first.trans bound)) small
  calc
    _ ≤ (‖B‖ ^ 3 * ‖h‖ ^ 2) * (1 - q)⁻¹ := by
      apply tsum_of_norm_bounded (geometric.mul_left (‖B‖ ^ 3 * ‖h‖ ^ 2))
      intro n
      calc
        _ ≤ ‖Δ ^ (n + 2)‖ * ‖B‖ := compositionNormBound _ _
        _ ≤ (‖B‖ * ‖h‖) ^ (n + 2) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (operatorPowerBound Δ first _) (norm_nonneg _)
        _ ≤ (q ^ n * (‖B‖ * ‖h‖) ^ 2) * ‖B‖ := by
          rw [pow_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ((norm_nonneg Δ).trans first) bound _) (sq_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [div_eq_mul_inv]
      ring

-- PDF 84:7–9. Express the little-o term as the difference from
-- the constant and linear terms of the series.
def inverseExpansionAt (A : X →L[K] Y) : Prop :=
  let B := operatorInverse A
  (fun h : X →L[K] Y => operatorInverse (A + h) - (B - (B.comp h).comp B))
    =o[𝓝 0] (fun h => h)

-- Split (10.36) into the terms of degrees zero and one and the remaining tail.
private theorem inverseRemainder_eq [CompleteSpace X] {A : X →L[K] Y}
    (member : A ∈ invertibleOperators K X Y) (h : X →L[K] Y)
    (small : ‖h‖ < ‖operatorInverse A‖⁻¹) :
    let B := operatorInverse A
    operatorInverse (A + h) - (B - (B.comp h).comp B) =
      ∑' n : ℕ, inverseSeriesTerm B h (n + 2) := by
  let B := operatorInverse A
  have expansion := (formula_10_36 member h small).2
  have initial : (∑ i ∈ Finset.range 2, inverseSeriesTerm B h i) = B - (B.comp h).comp B := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, sub_eq_add_neg]
    simp only [inverseSeriesTerm, pow_zero, pow_one]
    rfl
  have split := (expansion.summable.sum_add_tsum_nat_add 2).trans expansion.tsum_eq
  rw [initial] at split
  exact sub_eq_iff_eq_add.mpr (split.symm.trans (add_comm _ _))

-- Proposition 2, PDF 84:3–85:15. A fixed q = 1/2 works for all
-- sufficiently small increments. The quadratic bound is then o(h).
theorem proposition_10_3_2 [CompleteSpace X] {A : X →L[K] Y}
    (member : A ∈ invertibleOperators K X Y) :
    (∀ h : X →L[K] Y, ‖h‖ < ‖operatorInverse A‖⁻¹ →
      A + h ∈ invertibleOperators K X Y) ∧ inverseExpansionAt A := by
  refine ⟨fun h small => (formula_10_36 member h small).1, ?_⟩
  let B := operatorInverse A
  apply IsLittleO.of_bound
  intro ε pos
  by_cases zero : B = 0
  · -- When the inverse is zero, every vector of X is zero.
    have allZero (x : X) : x = 0 := by
      have fixed : B (A x) = x := (operatorInverse_spec member).1 x
      rw [← fixed, zero]
      rfl
    exact Eventually.of_forall fun h => by
      have vanishes (T : Y →L[K] X) : T = 0 := by
        ext y
        exact allZero _
      rw [vanishes (_ - _), norm_zero]
      exact mul_nonneg pos.le (norm_nonneg _)
  let C := ‖B‖ ^ 3 / (1 - 1 / 2)
  have nearby (c r : ℝ) (positive : 0 < r) :
      ∀ᶠ h : X →L[K] Y in 𝓝 0, c * ‖h‖ < r := by
    have limit : Tendsto (fun h : X →L[K] Y => c * ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using
        (show Tendsto (fun h : X →L[K] Y => h) (𝓝 0) (𝓝 0) from tendsto_id).norm.const_mul c
    exact limit.eventually (gt_mem_nhds positive)
  have radius : 0 < ‖B‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr zero)
  filter_upwards [nearby 1 _ radius, nearby ‖B‖ _ one_half_pos, nearby C ε pos]
    with h small bound estimate
  rw [one_mul] at small
  rw [inverseRemainder_eq member h small]
  apply (inverseSeriesTailBound B h bound.le one_half_lt_one).trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right estimate.le (norm_nonneg _)

-- (10.33) is the second conclusion, written with its error term exposed.
theorem formula_10_33 [CompleteSpace X] {A : X →L[K] Y}
    (member : A ∈ invertibleOperators K X Y) :
    let B := operatorInverse A
    (fun h : X →L[K] Y => operatorInverse (A + h) - (B - (B.comp h).comp B))
      =o[𝓝 0] (fun h => h) :=
  (proposition_10_3_2 member).2

abbrev LinearApproximationOfInverse := @formula_10_33
abbrev InvertiblePerturbationsAndInverseExpansion := @proposition_10_3_2

end
end Zorich.MathematicalAnalysis2.Chapter10
