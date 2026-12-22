import Vasudeva.MetricSpaces.Chapter02.TentSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Real Metric Filter
open scoped Topology

private lemma rescale (x : ℝ) :
    LacunaryCosine x = cos x + LacunaryCosine (3*x) / 2 := by
  have converges : Summable (fun n : ℕ => cos (3^n*x) / 2^n) := by
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^n), div_pow, one_pow]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
  unfold LacunaryCosine p100_l39
  rw [converges.tsum_eq_zero_add, ← tsum_div_const]
  simp only [pow_zero, one_mul, div_one]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ, pow_succ, mul_assoc, div_div]

private lemma extremeValue {x : ℝ} (extreme : |cos x| = 1) :
    LacunaryCosine x = 2 * cos x := by
  have unchanged (n : ℕ) : cos (3^n*x) = cos x := by
    induction n with
    | zero => simp
    | succ n previous =>
      rw [pow_succ', mul_assoc, cos_three_mul, previous]
      have square : cos x ^ 2 = 1 := by rw [← sq_abs, extreme]; norm_num
      rw [pow_succ, square]; ring
  calc
    LacunaryCosine x = ∑' n : ℕ, cos x * (1/2)^n := by
      apply tsum_congr
      intro n
      rw [unchanged, div_pow, one_pow, ← mul_div_assoc, mul_one]
    _ = 2 * cos x := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

private def bend (f : ℝ → ℝ) (y h : ℝ) := f (y+h) + f (y-h) - 2*f y

private lemma cosineBend (y h : ℝ) : |bend cos y h| ≤ h^2 := by
  have formula : bend cos y h = cos y * (2*(cos h - 1)) := by
    unfold bend; rw [cos_add, cos_sub]; ring
  rw [formula, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ?_
  rw [abs_le]
  constructor <;> linarith [one_sub_sq_div_two_le_cos (x := h), cos_le_one h, sq_nonneg h]

-- On the grid the high frequencies reinforce one another. The 9⁻ⁿ
-- term pays for the curvature of each low frequency on rescaling.
private lemma gridBend (n : ℕ) (j : ℤ) :
    3 / (2:ℝ)^n + 5 / 9^n ≤ |bend LacunaryCosine (j*(π/3^n)) (π/3^n)| := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, div_one, div_one, div_one, bend,
      extremeValue (x := j*π+π) (by rw [cos_add_pi, abs_neg, abs_cos_int_mul_pi]),
      extremeValue (x := j*π-π) (by rw [cos_sub_pi, abs_neg, abs_cos_int_mul_pi]),
      extremeValue (abs_cos_int_mul_pi j), cos_add_pi, cos_sub_pi]
    rw [show 2 * -cos (j*π) + 2 * -cos (j*π) - 2 * (2*cos (j*π)) =
      (-8)*cos (j*π) by ring, abs_mul, abs_cos_int_mul_pi]
    norm_num
  | succ n previous =>
    let h : ℝ := π / 3^(n+1)
    let y : ℝ := j*h
    have scale : 3*h = π/3^n := by unfold h; rw [pow_succ]; field_simp
    have center : 3*y = j*(π/3^n) := by unfold y; rw [mul_left_comm, scale]
    have difference : bend LacunaryCosine (j*(π/3^n)) (π/3^n) =
        2 * (bend LacunaryCosine y h - bend cos y h) := by
      unfold bend
      rw [rescale (y+h), rescale (y-h), rescale y, mul_add 3 y h, mul_sub 3 y h, center, scale]
      ring
    rw [difference, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at previous
    have error : h^2 ≤ 16/9^(n+1) := by
      unfold h
      rw [div_pow, ← pow_mul, mul_comm (n+1), pow_mul, show (3:ℝ)^2 = 9 by norm_num]
      exact div_le_div_of_nonneg_right (by nlinarith [pi_lt_four, pi_pos]) (by positivity)
    have estimate := (cosineBend y h).trans error
    change _ ≤ |bend LacunaryCosine y h|
    rw [pow_succ, pow_succ, ← div_div, ← div_div]
    rw [pow_succ, ← div_div] at estimate
    have triangle := dist_triangle (bend LacunaryCosine y h) 0 (bend cos y h)
    rw [dist_zero_right, dist_zero_left, Real.dist_eq, Real.norm_eq_abs, Real.norm_eq_abs]
      at triangle
    simp only [div_eq_mul_inv] at previous estimate ⊢
    linarith [show (0:ℝ) < (9^n : ℝ)⁻¹ by positivity]

theorem p100_l39_nowhere (x : ℝ) : ¬DifferentiableAt ℝ LacunaryCosine x := by
  intro differentiable
  obtain ⟨C, positive, bound⟩ := differentiable.isBigO_sub.exists_pos
  obtain ⟨δ, large, control⟩ := Metric.mem_nhds_iff.mp bound.bound
  have vanishes : Tendsto (fun n : ℕ => (2/3:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, small⟩ := (vanishes.eventually (gt_mem_nhds
    (show 0 < min (δ/(2*π)) (3/(8*C*π)) by positivity))).exists
  obtain ⟨short, tiny⟩ := lt_min_iff.mp small
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at short tiny
  let h := π / 3^n
  have hpos : 0 < h := by unfold h; positivity
  have smallStep : 2*h < δ := by
    unfold h
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have factor : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right factor pi_pos.le]
  let j := ⌊x/h⌋
  let y : ℝ := j*h
  have left : y ≤ x := (le_div_iff₀ hpos).mp (Int.floor_le _)
  have right : x < y+h := by
    have next := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (x/h))
    simpa [y, j, add_mul] using next
  have close (z : ℝ) (near : |z-x| ≤ 2*h) :
      |LacunaryCosine z - LacunaryCosine x| ≤ C*(2*h) := by
    have localBound := control (show z ∈ ball x δ by
      rw [mem_ball, Real.dist_eq]; exact near.trans_lt smallStep)
    simp only [Real.norm_eq_abs] at localBound
    exact localBound.trans (mul_le_mul_of_nonneg_left near positive.le)
  have upper : |bend LacunaryCosine y h| ≤ 8*C*h := by
    have middle := abs_le.mp (close y (by rw [abs_le]; constructor <;> linarith))
    have before := abs_le.mp (close (y-h) (by rw [abs_le]; constructor <;> linarith))
    have after := abs_le.mp (close (y+h) (by rw [abs_le]; constructor <;> linarith))
    rw [bend, abs_le]
    constructor <;> linarith [middle.1, middle.2, before.1, before.2, after.1, after.2]
  have lower : 3/(2:ℝ)^n ≤ 8*C*h :=
    (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 5/9^n)).trans ((gridBend n j).trans upper)
  unfold h at lower
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at lower
  linarith
abbrev NowhereDifferentiableLacunaryCosine := p100_l39_nowhere

end Vasudeva.MetricSpaces.Chapter02
