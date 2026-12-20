import Hunter.AnIntroductionToRealAnalysis.Chapter05.CosineSeries
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology
open scoped Real

private def bend (y h : ℝ) := fullWave (y + h) + fullWave (y - h) - 2 * fullWave y
private def stepSize := 2 * π / 3

private lemma cosine_bend (y h : ℝ) :
    Real.cos (y + h) + Real.cos (y - h) - 2 * Real.cos y ≤ h ^ 2 := by
  have e : Real.cos h = 1 - 2 * Real.sin (h / 2) ^ 2 := by
    simpa only [show 2 * (h / 2) = h by ring]
      using Real.cos_two_mul_eq_one_sub (h / 2)
  rw [Real.cos_add, Real.cos_sub, e]
  have hs : Real.sin (h / 2) ^ 2 ≤ (h / 2) ^ 2 := Real.sin_sq_le_sq
  nlinarith [mul_nonneg (show 0 ≤ Real.cos y + 1 by
      linarith [(abs_le.mp (Real.abs_cos_le_one y)).1])
    (sq_nonneg (Real.sin (h / 2)))]

private lemma bend_step (y h : ℝ) : bend y h ≤ h ^ 2 + 1 / 2 * bend (3 * y) (3 * h) := by
  unfold bend
  rw [(p073_l34 (y + h)).2, (p073_l34 (y - h)).2, (p073_l34 y).2, mul_add 3 y, mul_sub 3 y]
  linarith [cosine_bend y h]

private lemma bend_at_period (k : ℤ) : bend (k * (2 * π)) stepSize = -3 := by
  have hp := p072_l21.2.2.1
  have hc : Real.cos stepSize = -(1 / 2) := by
    rw [show stepSize = 2 * (π / 3) by unfold stepSize; ring,
      Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  have e : 3 * stepSize = 2 * π := by unfold stepSize; ring
  have h₀ := (p073_l34 0).2
  rw [mul_zero, Real.cos_zero] at h₀
  have h₁ := (p073_l34 stepSize).2
  rw [hc, e, show fullWave (2 * π) = fullWave 0 by simpa using hp 0] at h₁
  have h₂ := (p073_l34 (-stepSize)).2
  rw [Real.cos_neg, hc, mul_neg, e, show fullWave (-(2 * π)) = fullWave 0 by
    simpa using hp.sub_eq 0] at h₂
  rw [bend, add_comm ((k : ℝ) * (2 * π)), hp.int_mul k,
    sub_eq_neg_add ((k : ℝ) * (2 * π)), hp.int_mul k, hp.int_mul_eq]
  linarith

-- At scale n the finer frequencies cancel. A quadratic allowance absorbs all coarser ones.
private lemma bend_grid (n : ℕ) (k : ℤ) :
    bend (k * (2 * π) / 3 ^ n) (stepSize / 3 ^ n) ≤
      -(1 / 2 : ℝ) ^ (n + 1) - 2 / 7 * (stepSize / 3 ^ n) ^ 2 := by
  induction n with
  | zero =>
    rw [pow_zero, div_one, div_one, bend_at_period]
    unfold stepSize
    norm_num
    <;> nlinarith [Real.pi_le_four, Real.pi_pos]
  | succ n ih =>
    apply (bend_step _ _).trans
    have e (z : ℝ) : 3 * (z / 3 ^ (n + 1)) = z / 3 ^ n := by rw [pow_succ]; ring
    rw [e, e]
    have t := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    nth_rw 2 [← e stepSize] at t
    rw [pow_succ (1 / 2 : ℝ) (n + 1)]
    linarith

private lemma nearby_grid (x : ℝ) (n : ℕ) :
    ∃ k : ℤ, |k * (2 * π) / 3 ^ n - x| ≤ 2 * π / 3 ^ n := by
  let t := x * 3 ^ n / (2 * π)
  have hp : 0 < 2 * π := by positivity
  have h₁ := (le_div_iff₀ hp).mp (show (⌊t⌋ : ℝ) ≤ x * 3 ^ n / (2 * π) from Int.floor_le _)
  have h₂ := (div_lt_iff₀ hp).mp (show x * 3 ^ n / (2 * π) < (⌊t⌋ : ℝ) + 1 from
    Int.lt_floor_add_one _)
  refine ⟨⌊t⌋, ?_⟩
  have e (a : ℝ) : a / 3 ^ n - x = (a - x * 3 ^ n) / 3 ^ n := by field_simp
  rw [e, abs_div,
    abs_of_pos (by positivity : 0 < (3 : ℝ) ^ n)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

private lemma local_bend_bound {x y h r C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ z, |z - x| ≤ r → |fullWave z - fullWave x| ≤ C * |z - x|)
    (hy : |y - x| + |h| ≤ r) :
    -(4 * C * r) ≤ bend y h := by
  have hd (z : ℝ) (hz : |z - x| ≤ r) :=
    abs_le.mp ((hC z hz).trans (mul_le_mul_of_nonneg_left hz hc))
  have h₁ := hd (y + h) (by
    rw [show y + h - x = y - x + h by ring]
    exact (abs_add_le _ _).trans hy)
  have h₂ := hd (y - h) (by
    rw [show y - h - x = y - x + -h by ring]
    exact (abs_add_le _ _).trans (by rwa [abs_neg]))
  have h₃ := hd y (by linarith [abs_nonneg h])
  unfold bend
  linarith [h₁.1, h₂.1, h₃.2]

theorem p072_l21_nowhere (x : ℝ) : ¬ DifferentiableAt ℝ fullWave x := by
  intro hd
  obtain ⟨C, hc, hC⟩ := Asymptotics.isBigO_iff'.mp hd.hasDerivAt.isBigO_sub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hC
  let B := 2 * π + stepSize
  have hp : 0 < stepSize := by unfold stepSize; positivity
  have hb : 0 < B := by unfold B; positivity
  have ht : Tendsto (fun n : ℕ => (3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hg : Tendsto (fun n : ℕ => (3 / 2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn, hlarge⟩ := ((ht.eventually_gt_atTop (B / δ)).and
    (hg.eventually_gt_atTop (8 * C * B))).exists
  have hr : B / 3 ^ n < δ := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  obtain ⟨k, hk⟩ := nearby_grid x n
  have hnear : |k * (2 * π) / 3 ^ n - x| + |stepSize / 3 ^ n| ≤ B / 3 ^ n := by
    unfold B
    rw [abs_of_pos (by positivity : 0 < stepSize / 3 ^ n), add_div]
    exact add_le_add hk le_rfl
  have hlow := local_bend_bound (x := x) (r := B / 3 ^ n) hc.le (fun z hz => by
    have hm : z ∈ Metric.ball x δ := by rw [Metric.mem_ball, Real.dist_eq]; exact hz.trans_lt hr
    simpa only [Set.mem_setOf_eq, Real.norm_eq_abs] using hball hm) hnear
  have hup := bend_grid n k
  have h : (1 / 2 : ℝ) ^ (n + 1) ≤ 4 * C * (B / 3 ^ n) := by
    linarith [sq_nonneg (stepSize / 3 ^ n)]
  rw [pow_succ, div_pow, one_pow, ← mul_div_assoc (4 * C) B,
    le_div_iff₀ (by positivity)] at h
  rw [div_pow] at hlarge
  apply hlarge.not_ge
  linarith only [show (1 / (2 : ℝ) ^ n * (1 / 2)) * 3 ^ n = (3 ^ n / 2 ^ n) / 2 by ring, h]

abbrev FullSeriesNowhereDifferentiable := p072_l21_nowhere

theorem p072_l63 (x : ℝ) : ¬ DifferentiableAt ℝ tailWave x :=
  fun h => p072_l21_nowhere x ((Real.hasDerivAt_cos x).differentiableAt.add h)

abbrev TailSeriesNowhereDifferentiable := p072_l63

end Hunter.AnIntroductionToRealAnalysis.Chapter05
