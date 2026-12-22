import Copson.MetricSpaces.Chapter02.Sequences
import Mathlib.Analysis.MeanInequalities

noncomputable section
open Finset
namespace Copson.MetricSpaces.Chapter02

abbrev p033_l04 (K : Type*) [RCLike K] (p : ℝ) := lp (fun _ : ℕ => K) (ENNReal.ofReal p)
abbrev PowerSequences := p033_l04

variable {K : Type*} [RCLike K] {p : ℝ}

theorem p033_l05 (exponent : 1 < p) (x : ℕ → K) :
    Memℓp x (ENNReal.ofReal p) ↔ Summable (fun i => ‖x i‖ ^ p) := by
  have positive := zero_lt_one.trans exponent
  have realPower := ENNReal.toReal_ofReal positive.le
  have positiveReal : 0 < (ENNReal.ofReal p).toReal := by rwa [realPower]
  rw [memℓp_gen_iff positiveReal, realPower]
abbrev PowerSummabilityCriterion := @p033_l05

def p033_l08 (p : ℝ) (x y : PowerSequences K p) :=
  (∑' i, ‖x i - y i‖ ^ p) ^ (1 / p)
abbrev PowerDistance (p : ℝ) (x y : PowerSequences K p) := p033_l08 p x y

theorem p033_l12 (exponent : 1 < p) (x y : PowerSequences K p) (count : ℕ) :
    (∑ i ∈ range count, ‖x i - y i‖ ^ p) ^ (1 / p) ≤
      (∑ i ∈ range count, (‖x i‖ + ‖y i‖) ^ p) ^ (1 / p) := by
  have positive := zero_lt_one.trans exponent
  exact Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    (sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) positive.le)
    (by positivity)
abbrev FiniteDifferenceBound := @p033_l12

theorem p033_l13 (exponent : 1 < p) (x y : PowerSequences K p) (count : ℕ) :
    (∑ i ∈ range count, (‖x i‖ + ‖y i‖) ^ p) ^ (1 / p) ≤
      (∑ i ∈ range count, ‖x i‖ ^ p) ^ (1 / p) +
      (∑ i ∈ range count, ‖y i‖ ^ p) ^ (1 / p) :=
  Real.Lp_add_le_of_nonneg (range count) exponent.le
    (fun i _ => norm_nonneg (x i)) (fun i _ => norm_nonneg (y i))
abbrev PartialMinkowski := @p033_l13

theorem p033_l14 (exponent : 1 < p) (x y : PowerSequences K p) (count : ℕ) :
    (∑ i ∈ range count, ‖x i‖ ^ p) ^ (1 / p) +
      (∑ i ∈ range count, ‖y i‖ ^ p) ^ (1 / p) ≤
    (∑' i, ‖x i‖ ^ p) ^ (1 / p) + (∑' i, ‖y i‖ ^ p) ^ (1 / p) := by
  have positive := zero_lt_one.trans exponent
  have partialBound (z : PowerSequences K p) :
      (∑ i ∈ range count, ‖z i‖ ^ p) ^ (1 / p) ≤ (∑' i, ‖z i‖ ^ p) ^ (1 / p) := by
    have finite := (p033_l05 exponent z).mp (lp.memℓp z)
    exact Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
      (finite.sum_le_tsum _ fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  exact add_le_add (partialBound x) (partialBound y)
abbrev PartialToInfiniteBound := @p033_l14

theorem p033_l15 (exponent : 1 < p) (x y : PowerSequences K p) :
    Summable (fun i => ‖x i - y i‖ ^ p) :=
  (p033_l05 exponent (x - y)).mp (lp.memℓp (x - y))
abbrev DifferenceSeriesConverges := @p033_l15

private lemma powerNorm (exponent : 1 < p) (x : PowerSequences K p) :
    ‖x‖ = (∑' i, ‖x i‖ ^ p) ^ (1 / p) := by
  have positive := zero_lt_one.trans exponent
  have realPower := ENNReal.toReal_ofReal positive.le
  have positiveReal : 0 < (ENNReal.ofReal p).toReal := by rwa [realPower]
  rw [lp.norm_eq_tsum_rpow positiveReal, realPower]

private lemma powerDistanceEq (exponent : 1 < p) (x y : PowerSequences K p) :
    PowerDistance p x y = ‖x - y‖ := (powerNorm exponent (x - y)).symm

theorem p033_l09 (K : Type*) [RCLike K] (exponent : 1 < p) :
    IsMetric (PowerDistance (K := K) p) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal exponent.le⟩
  have same : PowerDistance (K := K) p = dist := by
    funext x y
    rw [powerDistanceEq exponent, dist_eq_norm]
  rw [same]
  exact p025_l13
abbrev PowerSequenceMetric := @p033_l09

theorem p033_l16 (exponent : 1 < p) (x y : PowerSequences K p) :
    PowerDistance p x y = 0 ↔ x = y := (p033_l09 K exponent).1 x y
abbrev PowerDistanceSeparation := @p033_l16

theorem p033_l18 (exponent : 1 < p) (x y : PowerSequences K p) :
    PowerDistance p x y ≤ (∑' i, ‖x i‖ ^ p) ^ (1 / p) + (∑' i, ‖y i‖ ^ p) ^ (1 / p) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal exponent.le⟩
  rw [powerDistanceEq exponent, ← powerNorm exponent x, ← powerNorm exponent y]
  exact norm_sub_le _ _
abbrev InfiniteDifferenceBound := @p033_l18

theorem p033_l20 (exponent : 1 < p) (x y : PowerSequences K p) :
    Memℓp (fun i => x i - y i) (ENNReal.ofReal p) :=
  (p033_l05 exponent _).mpr (p033_l15 exponent x y)
abbrev ClosedUnderDifferences := @p033_l20

theorem p033_l22 (exponent : 1 < p) (a b c : PowerSequences K p) :
    PowerDistance p b c ≤ PowerDistance p a b + PowerDistance p a c :=
  (p033_l09 K exponent).2 a b c
abbrev PowerSequenceTriangle := @p033_l22

end Copson.MetricSpaces.Chapter02
