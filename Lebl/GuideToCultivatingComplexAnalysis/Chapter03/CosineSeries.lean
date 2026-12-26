import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Filter Real
open scoped Topology

namespace CosineSeries

/-- Halve the amplitudes while multiplying each frequency by twenty. -/
def term (n : ℕ) (x : ℝ) := (1 / 2 : ℝ) ^ n * cos (20 ^ n * x * π)

def wave (x : ℝ) := ∑' n, term n x

lemma majorant (n : ℕ) (x : ℝ) : ‖term n x‖ ≤ (1 / 2 : ℝ) ^ n := by
  rw [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

lemma geometric : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma continuous : Continuous wave :=
  continuous_tsum (f := term) (fun _ => by unfold term; fun_prop) geometric majorant

lemma converges (x : ℝ) : Summable (fun n => term n x) :=
  Summable.of_norm_bounded geometric (fun n => majorant n x)

/-- On the grid of spacing 20⁻ᵐ, all higher frequencies complete a
whole number of turns. They make no contribution to a grid increment. -/
def grid (m : ℕ) (k : ℤ) : ℝ := (k : ℝ) / 20 ^ m

lemma spacing (m : ℕ) (k : ℤ) : grid m (k + 1) - grid m k = 1 / 20 ^ m := by
  simp only [grid, Int.cast_add, Int.cast_one]
  ring

lemma higher {m n : ℕ} (later : m < n) (k : ℤ) :
    term n (grid m k) = (1 / 2 : ℝ) ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n from later)
  unfold term grid
  have turns : 20 ^ (m + 1 + r) * ((k : ℝ) / 20 ^ m) * π =
      ((10 * (20 : ℤ) ^ r * k : ℤ) : ℝ) * (2 * π) := by
    push_cast
    rw [pow_add, pow_succ]
    field_simp
    ring
  rw [turns, cos_int_mul_two_pi, mul_one]

lemma principal (m : ℕ) (k : ℤ) :
    |term m (grid m (k + 1)) - term m (grid m k)| = 2 * (1 / 2 : ℝ) ^ m := by
  have atGrid (j : ℤ) : term m (grid m j) = (1 / 2 : ℝ) ^ m * cos (j * π) := by
    unfold term grid
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [atGrid, atGrid, Int.cast_add, Int.cast_one, add_mul, one_mul, cos_add_pi,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), show -cos (k * π) - cos (k * π) =
      -2 * cos (k * π) by ring, abs_mul, abs_cos_int_mul_pi]
  norm_num
  ring

lemma lowerTerm (m n : ℕ) (k : ℤ) :
    |term n (grid m (k + 1)) - term n (grid m k)| ≤ 10 ^ n * π / 20 ^ m := by
  unfold term
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (by positivity)).trans ?_
  rw [← sub_mul, ← mul_sub, spacing, abs_of_nonneg (by positivity)]
  have scale : (1 / 2 : ℝ) ^ n * 20 ^ n = 10 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [← scale]
  exact le_of_eq (by ring)

/-- The lower frequencies together cost at most one half of the
principal increment. -/
lemma lowerTerms (m : ℕ) (k : ℤ) :
    |∑ n ∈ Finset.range m, (term n (grid m (k + 1)) - term n (grid m k))| ≤
      (1 / 2 : ℝ) ^ m := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s := Finset.range m) (fun n _ => lowerTerm m n k)).trans ?_)
  rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ (by positivity), ← mul_pow]
  norm_num
  have geom := geom_sum_mul (10 : ℝ) m
  have sumpos : 0 ≤ ∑ n ∈ Finset.range m, (10 : ℝ) ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left pi_lt_four.le sumpos]

lemma increment (m : ℕ) (k : ℤ) :
    (1 / 2 : ℝ) ^ m ≤ |wave (grid m (k + 1)) - wave (grid m k)| := by
  unfold wave
  rw [← (converges _).tsum_sub (converges _), tsum_eq_sum (s := Finset.range (m + 1)),
    Finset.sum_range_succ]
  · have small := lowerTerms m k
    have large := principal m k
    have bound := abs_sub_abs_le_abs_sub
      (term m (grid m (k + 1)) - term m (grid m k))
      (-(∑ n ∈ Finset.range m, (term n (grid m (k + 1)) - term n (grid m k))))
    rw [abs_neg, sub_neg_eq_add, add_comm (term m _ - _)] at bound
    linarith
  · intro n hn
    have later : m < n := le_of_not_gt (mt Finset.mem_range.mpr hn)
    exact sub_eq_zero.mpr ((higher later _).trans (higher later _).symm)

/-- A derivative at x would bound the two slopes from x to the ends
of every sufficiently short grid interval containing x. Adding the
two estimates contradicts the lower bound for its full increment. -/
lemma nowhere (x : ℝ) : ¬DifferentiableAt ℝ wave x := by
  intro d
  obtain ⟨C, pos, bound⟩ := d.isBigO_sub.exists_pos
  obtain ⟨r, hr, near⟩ := Metric.mem_nhds_iff.mp bound.bound
  obtain ⟨m, large⟩ := pow_unbounded_of_one_lt (max C (1/r)) (show (1 : ℝ) < 10 by norm_num)
  have positive : (0 : ℝ) < 20 ^ m := by positivity
  have tiny : (1 : ℝ) / 20 ^ m < r := by
    have shifted : 1 / r < (20 : ℝ) ^ m :=
      ((le_max_right _ _).trans_lt large).trans_le
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
    rw [div_lt_iff₀ hr, mul_comm] at shifted
    exact (div_lt_iff₀ positive).mpr shifted
  let k := ⌊x * 20 ^ m⌋
  have left : grid m k ≤ x := (div_le_iff₀ positive).mpr (Int.floor_le _)
  have right : x < grid m (k + 1) := by
    unfold grid
    rw [lt_div_iff₀ positive, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have width := spacing m k
  have localBound (y : ℝ) (hy : grid m k ≤ y) (hz : y ≤ grid m (k+1)) :
      |wave y - wave x| ≤ C * |y - x| := by
    have sm : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    simpa only [Set.mem_setOf_eq, Real.norm_eq_abs] using near sm
  have l := localBound _ le_rfl (left.trans right.le)
  have u := localBound _ (left.trans right.le) le_rfl
  rw [abs_of_nonpos (sub_nonpos.mpr left), abs_sub_comm] at l
  rw [abs_of_pos (sub_pos.mpr right)] at u
  have cost := (increment m k).trans
    ((abs_sub_le (wave (grid m (k + 1))) (wave x) (wave (grid m k))).trans (add_le_add u l))
  have total : (1 / 2 : ℝ) ^ m ≤ C * (1 / 20 ^ m) := by
    rw [← width]
    linarith
  rw [← mul_div_assoc, mul_one, le_div_iff₀ positive, ← mul_pow] at total
  norm_num at total
  exact (lt_of_le_of_lt (le_max_left _ _) large).not_ge total

end CosineSeries

/-- A supplied example for the real-variable comparison on p. 74. -/
theorem p074_l27 : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, ¬DifferentiableAt ℝ g x :=
  ⟨CosineSeries.wave, CosineSeries.continuous, CosineSeries.nowhere⟩
abbrev RoughContinuousIntegrand := p074_l27

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
