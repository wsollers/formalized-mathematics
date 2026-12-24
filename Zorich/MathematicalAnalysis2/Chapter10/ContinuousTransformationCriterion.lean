import Zorich.MathematicalAnalysis2.Chapter10.BoundedTransformations
import Zorich.MathematicalAnalysis2.Chapter10.UnitVectorNorm
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.TFAE

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

variable {K : Type*} [RCLike K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]
  (A : multilinearTransformations K X Y)

-- PDF 73:18–39. In the expansion of A(x+h) − A(x) the terms
-- correspond to nonempty sets of slots in which h replaces x.
private theorem continuousOfProductBound (bounded : definition_10_2_4 A) : Continuous A := by
  obtain ⟨M, bound⟩ := bounded
  apply continuous_iff_continuousAt.mpr
  intro x
  let subsets := (Finset.univ : Finset (Finset (Fin n))).erase ∅
  let error := fun y : ∀ i, X i =>
    ∑ s ∈ subsets, M * ∏ i, ‖s.piecewise (y - x) x i‖
  have estimate (y : ∀ i, X i) : ‖A y - A x‖ ≤ error y := by
    have expansion : A y - A x = ∑ s ∈ subsets, A (s.piecewise (y - x) x) := by
      unfold subsets
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ← A.map_add_univ, sub_add_cancel]
      simp
    rw [expansion]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => bound (s.piecewise (y - x) x))
  -- Every term has at least one factor tending to zero.
  have zero : error x = 0 := by
    apply Finset.sum_eq_zero
    intro s member
    obtain ⟨i, chosen⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp member).1
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Finset.piecewise, chosen]), mul_zero]
  have continuous : Continuous error := by
    apply continuous_finsetSum
    intro s _
    apply continuous_const.mul
    apply continuous_finsetProd
    intro i _
    by_cases chosen : i ∈ s
    · simp only [Finset.piecewise, if_pos chosen, Pi.sub_apply]
      exact ((continuous_apply i).sub continuous_const).norm
    simp only [Finset.piecewise, if_neg chosen]
    exact continuous_const
  apply Metric.continuousAt_iff.mpr
  intro ε positive
  obtain ⟨δ, radius, close⟩ :=
    Metric.continuousAt_iff.mp (continuous.continuousAt (x := x)) ε positive
  refine ⟨δ, radius, ?_⟩
  intro y near
  have small := close near
  rw [zero, Real.dist_eq, sub_zero] at small
  rw [dist_eq_norm]
  exact (estimate y).trans_lt ((le_abs_self _).trans_lt small)

-- PDF 73:41–48. Use half the available radius to stay strictly
-- inside the neighborhood for every tuple of unit vectors.
private theorem finiteOfContinuousAtZero (atZero : ContinuousAt A 0) :
    definition_10_2_3 A < ∞ := by
  obtain ⟨δ, positive, near⟩ := Metric.continuousAt_iff.mp atZero 1 one_pos
  let r := δ / 2
  have radius : 0 < r := half_pos positive
  have scalar : ‖(r : K)‖ = r := by rw [RCLike.norm_ofReal, abs_of_pos radius]
  rw [(formula_10_25 A).1.trans (formula_10_25 A).2]
  refine lt_of_le_of_lt (b := ENNReal.ofReal ((1 + ‖A 0‖) / r ^ n)) ?_ ENNReal.ofReal_lt_top
  unfold unitOutputSup
  apply iSup₂_le
  intro e unit
  let scaled := fun i => (r : K) • e i
  have inside : dist scaled 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff positive]
    intro i
    rw [show scaled i = (r : K) • e i from rfl, norm_smul, scalar, unit i, mul_one]
    exact half_lt_self positive
  have small := near inside
  rw [dist_eq_norm] at small
  -- The extra term ‖A 0‖ vanishes for positive arity. Retaining it
  -- also includes the empty product, when A is constant.
  have output : ‖A scaled‖ ≤ 1 + ‖A 0‖ := by
    calc
      _ = ‖A scaled - A 0 + A 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add small.le le_rfl)
  unfold scaled at output
  rw [A.map_smul_univ (fun _ => (r : K)) e, norm_smul, norm_prod] at output
  simp only [scalar, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at output
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (pow_pos radius n), mul_comm]
  exact output

-- PDF 73:7–48, Proposition 1. Follow the cycle a → b → c → d → a.
theorem proposition_10_2_1 :
    List.TFAE [definition_10_2_3 A < ∞, definition_10_2_4 A, Continuous A, ContinuousAt A 0] := by
  tfae_have 1 → 2 := fun finite => ⟨_, formula_10_27 A finite⟩
  tfae_have 2 → 3 := continuousOfProductBound A
  tfae_have 3 → 4 := fun continuous => continuous.continuousAt
  tfae_have 4 → 1 := finiteOfContinuousAtZero A
  tfae_finish

abbrev MultilinearContinuityCriterion := @proposition_10_2_1

end Zorich.MathematicalAnalysis2.Chapter10
