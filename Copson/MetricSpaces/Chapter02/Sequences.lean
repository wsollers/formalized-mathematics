import Copson.MetricSpaces.Chapter02.Compression
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter02

variable {K : Type*} [RCLike K]

private def coordinateCost (weight : ℕ → ℝ) (x y : ℕ → K) (i : ℕ) :=
  weight i * Compressed dist (x i) (y i)

def p032_l17 (weight : ℕ → ℝ) (x y : ℕ → K) :=
  ∑' i, weight i * (‖x i - y i‖ / (1 + ‖x i - y i‖))
abbrev WeightedDistance {K : Type*} [RCLike K] (weight : ℕ → ℝ) (x y : ℕ → K) :=
  p032_l17 weight x y

private lemma costFormula (weight : ℕ → ℝ) (x y : ℕ → K) :
    WeightedDistance weight x y = ∑' i, coordinateCost weight x y i := by
  simp only [WeightedDistance, p032_l17, coordinateCost, Compressed, p026_l28, dist_eq_norm]

variable {weight : ℕ → ℝ}

private lemma costBounds (positive : ∀ i, 0 < weight i) (x y : ℕ → K) (i : ℕ) :
    0 ≤ coordinateCost weight x y i ∧ coordinateCost weight x y i < weight i :=
  ⟨mul_nonneg (positive i).le (p027_l07 p025_l13 (x i) (y i)).1,
    mul_lt_of_lt_one_right (positive i) (p027_l07 p025_l13 (x i) (y i)).2⟩

theorem p032_l20 (positive : ∀ i, 0 < weight i) (finite : Summable weight) (x y : ℕ → K) :
    Summable fun i => weight i * (‖x i - y i‖ / (1 + ‖x i - y i‖)) := by
  have convergence : Summable (coordinateCost weight x y) :=
    Summable.of_nonneg_of_le (fun i => (costBounds positive x y i).1)
      (fun i => (costBounds positive x y i).2.le) finite
  simpa only [coordinateCost, Compressed, p026_l28, dist_eq_norm] using
    (show Summable (fun i => coordinateCost weight x y i) from convergence)
abbrev WeightedSeriesConverges := @p032_l20

theorem p032_l21 (K : Type*) [RCLike K] (positive : ∀ i, 0 < weight i)
    (finite : Summable weight) : IsMetric (WeightedDistance (K := K) weight) := by
  have summable (x y : ℕ → K) : Summable (coordinateCost weight x y) :=
    Summable.of_nonneg_of_le (fun i => (costBounds positive x y i).1)
      (fun i => (costBounds positive x y i).2.le) finite
  constructor
  · intro x y
    constructor
    · intro zero
      rw [costFormula] at zero
      funext i
      by_contra different
      have nonzero : Compressed dist (x i) (y i) ≠ 0 := mt (p026_l32 p025_l13 _ _).mp different
      have positiveTerm : 0 < coordinateCost weight x y i :=
        mul_pos (positive i) (lt_of_le_of_ne (p027_l07 p025_l13 _ _).1 nonzero.symm)
      exact ((summable x y).tsum_pos (fun j => (costBounds positive x y j).1) i positiveTerm).ne'
        zero
    · rintro rfl
      simp [WeightedDistance, p032_l17]
  · intro x y z
    rw [costFormula, costFormula, costFormula, ← (summable x y).tsum_add (summable x z)]
    apply (summable y z).tsum_le_tsum _ ((summable x y).add (summable x z))
    intro i
    change coordinateCost weight y z i ≤ coordinateCost weight x y i + coordinateCost weight x z i
    unfold coordinateCost
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((p027_l02 p025_l13).2 (x i) (y i) (z i)) (positive i).le
abbrev WeightedSequenceMetric := @p032_l21

theorem p032_l23 (positive : ∀ i, 0 < weight i) (finite : Summable weight) (x y : ℕ → K) :
    WeightedDistance weight x y < ∑' i, weight i := by
  rw [costFormula]
  exact Summable.tsum_lt_tsum_of_nonneg (fun i => (costBounds positive x y i).1)
    (fun i => (costBounds positive x y i).2.le) (costBounds positive x y 0).2 finite
abbrev StrictWeightBound := @p032_l23

theorem p032_l23_b (K : Type*) [RCLike K] (positive : ∀ i, 0 < weight i)
    (finite : Summable weight) : IsBoundedMetric (WeightedDistance (K := K) weight) :=
  ⟨_, finite.tsum_pos (fun i => (positive i).le) 0 (positive 0),
    fun x y => (p032_l23 positive finite x y).le⟩
abbrev WeightedSpaceBounded := @p032_l23_b

abbrev p032_l24 (K : Type*) [RCLike K] := lp (fun _ : ℕ => K) ∞
abbrev BoundedSequences := p032_l24

theorem p032_l24_b (x : ℕ → K) :
    Memℓp x ∞ ↔ BddAbove (Set.range fun i => ‖x i‖) := memℓp_infty_iff
abbrev BoundedSequenceCriterion := @p032_l24_b

theorem p032_l26 (x y : BoundedSequences K) : dist x y = ⨆ i, ‖x i - y i‖ := by
  rw [dist_eq_norm, lp.norm_eq_ciSup, lp.coeFn_sub] <;> rfl
abbrev BoundedSequenceDistance := @p032_l26

theorem p033_l03 (x y : BoundedSequences K) {factor : ℝ} (positive : 0 < factor) :
    dist (factor • x) (factor • y) = factor * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg positive.le]
abbrev SupDistanceScaling := @p033_l03

theorem p033_l02 (K : Type*) [RCLike K] :
    ¬ IsBoundedMetric (dist : BoundedSequences K → BoundedSequences K → ℝ) := by
  rintro ⟨bound, positive, upper⟩
  let unit : BoundedSequences K := lp.single ∞ 0 (1 : K)
  have length : dist unit 0 = 1 := by
    rw [dist_zero_right]
    unfold unit
    rw [lp.norm_single (by simp), norm_one]
  have exceeds := upper ((bound + 1) • unit) ((bound + 1) • (0 : BoundedSequences K))
  rw [p033_l03 _ _ (by positivity), length] at exceeds
  linarith
abbrev SupSequenceSpaceUnbounded := p033_l02

end Copson.MetricSpaces.Chapter02
