import Vasudeva.MetricSpaces.Chapter02.Oscillation

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Filter Metric
open scoped Topology Classical

def denominatorAt (x : ℝ) (k : ℕ) := 0 < k ∧ ∃ m : ℤ, x = (m : ℝ)/k

private lemma hasDenominator {x : ℝ} (rational : x ∈ rationalPoints) :
    ∃ k, denominatorAt x k := by
  obtain ⟨q, rfl⟩ := rational
  exact ⟨q.den, q.den_pos, q.num, Rat.cast_def q⟩

def example_2_4_15 (x : ℝ) : ℝ :=
  if rational : x ∈ rationalPoints then 1 / (Nat.find (hasDenominator rational) : ℝ) else 0
abbrev PopcornFunction := example_2_4_15

theorem p104_l19 {x : ℝ} (rational : x ∈ rationalPoints) :
    ∃ k, IsLeast {n | denominatorAt x n} k ∧ PopcornFunction x = 1 / (k : ℝ) := by
  have existsDen := hasDenominator rational
  exact ⟨Nat.find existsDen, ⟨Nat.find_spec existsDen, fun _ member =>
    Nat.find_min' existsDen member⟩, dif_pos rational⟩
abbrev LeastDenominatorValue := @p104_l19

theorem p104_l24 {x : ℝ} (rational : x ∈ rationalPoints) : ¬ContinuousAt PopcornFunction x := by
  obtain ⟨k, least, value⟩ := p104_l19 rational
  have positive : 0 < PopcornFunction x := by
    rw [value]
    have : 0 < k := least.1.1
    positivity
  intro continuous
  obtain ⟨δ, large, close⟩ := Metric.continuousAt_iff.mp continuous _ positive
  obtain ⟨y, irrational, near⟩ := dense_irrational.exists_mem_open isOpen_ball
    (show (ball x δ).Nonempty from ⟨x, mem_ball_self large⟩)
  have zero : PopcornFunction y = 0 := dif_neg (show y ∉ rationalPoints from irrational)
  have wrong := close near
  rw [zero, Real.dist_eq, zero_sub, abs_neg, abs_of_pos positive] at wrong
  exact lt_irrefl _ wrong
abbrev PopcornDiscontinuousAtRationals := @p104_l24

theorem p104_l43 {N : ℕ} (positive : 0 < N) {x y : ℝ}
    (left : ∃ k ≤ N, denominatorAt x k) (right : ∃ k ≤ N, denominatorAt y k)
    (different : x ≠ y) : 1/(N : ℝ)^2 ≤ |x-y| := by
  obtain ⟨k, small, nonzero, a, rfl⟩ := left
  obtain ⟨l, smaller, nonzero', b, rfl⟩ := right
  have kpos : (0:ℝ) < k := by positivity
  have lpos : (0:ℝ) < l := by positivity
  have distinct : a*l - b*k ≠ (0 : ℤ) := by
    intro equal
    apply different
    rw [div_eq_div_iff kpos.ne' lpos.ne']
    exact_mod_cast sub_eq_zero.mp equal
  have gap : (1 : ℤ) ≤ |a*l - b*k| := Int.one_le_abs distinct
  have scaled : (1:ℝ) ≤ |(a:ℝ)*l - (b:ℝ)*k| := by exact_mod_cast gap
  rw [div_sub_div _ _ kpos.ne' lpos.ne', mul_comm (k:ℝ) (b:ℝ), abs_div,
    abs_of_pos (mul_pos kpos lpos)]
  refine div_le_div₀ (abs_nonneg _) scaled (by positivity) ?_
  rw [sq]
  exact mul_le_mul (by exact_mod_cast small) (by exact_mod_cast smaller) lpos.le (by positivity)
abbrev BoundedDenominatorSeparation := @p104_l43

theorem p104_l39 (c : ℝ) {N : ℕ} (positive : 0 < N) :
    (ball c (1/(2*(N : ℝ)^2)) ∩ {x | ∃ k ≤ N, denominatorAt x k}).Subsingleton := by
  intro x left y right
  by_contra different
  have gap := p104_l43 positive left.2 right.2 different
  rw [← Real.dist_eq] at gap
  have half : 1/(2*(N : ℝ)^2) = (1/(N : ℝ)^2)/2 := by rw [div_div, mul_comm]
  have first := mem_ball.mp left.1
  have second := mem_ball.mp right.1
  rw [half] at first second
  linarith [dist_triangle_right x y c]
abbrev OneSmallDenominatorPerWindow := @p104_l39

theorem p104_l37 {x : ℝ} (irrational : Irrational x) : ContinuousAt PopcornFunction x := by
  rw [Metric.continuousAt_iff]
  intro ε positive
  obtain ⟨n, small⟩ := smallRadius positive
  obtain ⟨δ, large, avoid⟩ := Metric.mem_nhds_iff.mp
    (irrational.eventually_forall_le_dist_cast_div_of_denom_le n)
  have separated := avoid (show δ/2 ∈ ball (0 : ℝ) δ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos large)]; linarith)
  refine ⟨δ/2, half_pos large, fun y near => ?_⟩
  have zero : PopcornFunction x = 0 := dif_neg (show x ∉ rationalPoints from irrational)
  rw [zero, Real.dist_eq, sub_zero]
  by_cases rational : y ∈ rationalPoints
  · obtain ⟨k, least, value⟩ := p104_l19 rational
    obtain ⟨_, m, equal⟩ := least.1
    have bigger : n < k := by
      by_contra! smaller
      rw [dist_comm, equal] at near
      exact near.not_ge (separated k smaller m)
    have order : (n : ℝ)+1 ≤ k := by exact_mod_cast bigger
    rw [value, abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity) order).trans_lt small
  · rw [show PopcornFunction y = 0 from dif_neg rational, abs_zero]
    exact positive
abbrev PopcornContinuousAtIrrationals := @p104_l37

theorem p104_l23 (x : ℝ) : ContinuousAt PopcornFunction x ↔ Irrational x :=
  ⟨fun continuous rational => p104_l24 rational continuous, p104_l37⟩
abbrev PopcornContinuitySet := p104_l23
end Vasudeva.MetricSpaces.Chapter02
