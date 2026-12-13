import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §8.2. The left tags use indices 0 through n − 1; the right tags use
1 through n. Only positive n enter the mesh estimate. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Filter Set Topology

variable {a b I : ℝ} {f : ℝ → ℝ}

private theorem equalEndpointSums (hI : HasRiemannIntegral f a b I) (σ : ℕ → ℕ)
    (ht : ∀ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x →
      TagsOn n x (fun k => x (σ k))) :
    Tendsto (fun n : ℕ => (b - a) / n *
      ∑ k ∈ Finset.range n, f (a + (σ k : ℝ) / n * (b - a))) atTop (𝓝 I) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hI.2 ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (b - a)).eventually (gt_mem_nhds hδ)] with n hn hδn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let x (k : ℕ) := a + (k : ℝ) / n * (b - a)
  have dx (k : ℕ) : x (k + 1) - x k = (b - a) / n := by
    simp only [x, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  have hp : IntervalPartition a b n x := by
    refine ⟨hn, by simp [x], ?_, ?_⟩
    · simp only [x, div_self hn'.ne', one_mul]
      ring
    · intro k _
      rw [← sub_pos, dx]
      exact div_pos (sub_pos.mpr hI.1) hn'
  have hm : MeshBelow n x δ := by
    intro k _
    rw [dx]
    exact hδn
  have he := h n x (fun k => x (σ k)) hp hm (ht n x hp)
  simpa only [TaggedSum, p510_l19, dx, ← Finset.mul_sum, Real.dist_eq] using he

theorem corollary_8_3 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => (b - a) / n *
      ∑ k ∈ Finset.range n, f (a + (k : ℝ) / n * (b - a)))
      atTop (𝓝 (∫ x in a..b, f x)) :=
  equalEndpointSums (continuous_hasRiemannIntegral hab hf) id (fun _ _ hp => leftTags hp)

abbrev EqualPartitionLeftEndpointLimit := @corollary_8_3

theorem equalRightEndpointSums (hI : HasRiemannIntegral f a b I) :
    Tendsto (fun n : ℕ => (b - a) / n *
      ∑ k ∈ Finset.Icc 1 n, f (a + (k : ℝ) / n * (b - a))) atTop (𝓝 I) := by
  have h := equalEndpointSums hI (fun k => k + 1) (fun _ _ hp => rightTags hp)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let g (k : ℕ) := f (a + (k : ℝ) / n * (b - a))
  have hs := Finset.sum_Ico_add' g 0 n 1
  rw [Nat.Ico_zero_eq_range, zero_add, Finset.Ico_add_one_right_eq_Icc] at hs
  exact congrArg (fun z : ℝ => (b - a) / n * z) hs

theorem exercise_8_2_11 :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∑ k ∈ Finset.Icc 1 n, 1 / ((n : ℝ) + k) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hf : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Icc 1 2) := by
    refine continuousOn_const.div₀ (continuousOn_id.pow 2) ?_
    intro x hx
    exact pow_ne_zero 2 (zero_lt_one.trans_le hx.1).ne'
  have h := equalRightEndpointSums (continuous_hasRiemannIntegral (by norm_num : (1 : ℝ) < 2) hf)
  have he : (∫ x in (1 : ℝ)..2, 1 / x ^ 2) = (1 / 2 : ℝ) := by
    have h₀ : (0 : ℝ) ∉ uIcc 1 2 := by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num [mem_Icc]
    have hpow (x : ℝ) : 1 / x ^ 2 = x ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, one_div]
    simp_rw [hpow]
    rw [integral_zpow (n := -2) (Or.inr ⟨by norm_num, h₀⟩)]
    norm_num
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hk : 1 + (k : ℝ) / n = ((n : ℝ) + k) / n := by
    rw [add_div, div_self hn'.ne']
  rw [hk, div_pow, one_div_div, ← mul_div_assoc, sq (n : ℝ), ← mul_assoc,
    one_div_mul_cancel hn'.ne', one_mul, mul_one_div]

abbrev ScaledReciprocalSquareBlockLimit := exercise_8_2_11

theorem exercise_8_2_12 (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / n))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  simpa only [sub_zero, zero_add, mul_one] using
    equalRightEndpointSums (continuous_hasRiemannIntegral zero_lt_one hf)

abbrev UnitIntervalRightEndpointLimit := @exercise_8_2_12

theorem exercise_8_2_13 :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, Real.exp ((k : ℝ) / n)) / (n : ℝ))
      atTop (𝓝 (Real.exp 1 - 1)) := by
  simpa only [integral_exp, Real.exp_zero, one_div_mul_eq_div] using
    exercise_8_2_12 (f := Real.exp) Real.continuous_exp.continuousOn

abbrev ExponentialRightEndpointAverageLimit := exercise_8_2_13

end Bruckner.ElementaryRealAnalysis.Chapter08
