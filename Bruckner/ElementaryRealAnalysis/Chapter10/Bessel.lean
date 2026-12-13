import Bruckner.ElementaryRealAnalysis.Chapter09.UniformDerivativesLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! §10.4, Exercise 5. In the auxiliary variable `z = -(x/2)²` the
derivative simply shifts one of the factorials. The bound by the
exponential series works on every bounded interval, including at zero. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set
open Chapter03 (OrderedSum)

def BesselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * x ^ (2 * k) / ((k.factorial : ℝ) ^ 2 * 2 ^ (2 * k))

def BesselJ1 (x : ℝ) : ℝ := -deriv BesselJ0 x

private def besselTerm (m k : ℕ) (z : ℝ) : ℝ :=
  z ^ k / (k.factorial : ℝ) / ((k + m).factorial : ℝ)

private def besselSeries (m : ℕ) (z : ℝ) : ℝ := ∑' k, besselTerm m k z

private theorem besselBound (m k : ℕ) {z r : ℝ} (hz : |z| ≤ r) :
    ‖besselTerm m k z‖ ≤ r ^ k / (k.factorial : ℝ) := by
  have hfac : (1 : ℝ) ≤ ((k + m).factorial : ℝ) :=
    Nat.one_le_cast_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [besselTerm, norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs z]
  have hn : 0 ≤ |z| ^ k / (k.factorial : ℝ) := by positivity
  exact (div_le_self hn hfac).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg z) hz k) (Nat.cast_nonneg _))

private theorem besselSum (m : ℕ) (z : ℝ) :
    HasSum (fun k => besselTerm m k z) (besselSeries m z) := by
  exact (Summable.of_norm_bounded (f := fun k => besselTerm m k z)
    (NormedSpace.expSeries_div_summable |z|) (fun k => besselBound m k le_rfl)).hasSum

private theorem besselPrefixDerivative (n : ℕ) (z : ℝ) :
    HasDerivAt (Chapter09.FunctionPartialSum (besselTerm 0) (n + 1))
      (Chapter09.FunctionPartialSum (besselTerm 1) n z) z := by
  have hd (k : ℕ) : HasDerivAt (besselTerm 0 (k + 1)) (besselTerm 1 k z) z := by
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply (((hasDerivAt_pow (k + 1) z).div_const ((k + 1).factorial : ℝ)).div_const
      ((k + 1).factorial : ℝ)).congr_deriv
    unfold besselTerm
    rw [Nat.add_sub_cancel, Nat.factorial_succ k, Nat.cast_mul, mul_div_mul_left _ _ hk]
  have hs := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k => besselTerm 0 (k + 1)) (A' := fun k => besselTerm 1 k z)
    (fun k _ => hd k)
  have hzero (y : ℝ) : besselTerm 0 0 y = 1 := by simp [besselTerm]
  change HasDerivAt (fun y => ∑ k ∈ Finset.range (n + 1), besselTerm 0 k y)
    (∑ k ∈ Finset.range n, besselTerm 1 k z) z
  simpa only [Finset.sum_range_succ', hzero] using hs.add_const 1

private theorem besselDerivative (z : ℝ) :
    HasDerivAt (besselSeries 0) (besselSeries 1 z) z := by
  let r := |z| + 1
  obtain ⟨hl, hr⟩ := abs_lt.mp (show |z| < r from lt_add_one _)
  have hu : Chapter09.UniformSeriesOn (besselTerm 1) (besselSeries 1) (Icc (-r) r) :=
    tendstoUniformlyOn_tsum_nat (f := besselTerm 1) (NormedSpace.expSeries_div_summable r)
      (fun k _ hy => besselBound 1 k (abs_le.mpr hy))
  have hp : Chapter09.PointwiseLimitOn
      (fun n => Chapter09.FunctionPartialSum (besselTerm 0) (n + 1))
      (besselSeries 0) (Icc (-r) r) :=
    fun y _ => (Chapter03.p143_l06 _ _).mp (besselSum 0 y).tendsto_sum_nat
  have hd := Chapter09.p604_l49
    (F := fun n => Chapter09.FunctionPartialSum (besselTerm 0) (n + 1))
    (D := Chapter09.FunctionPartialSum (besselTerm 1))
    (fun n y _ => (besselPrefixDerivative n y).hasDerivWithinAt) hu hp z ⟨hl.le, hr.le⟩
  exact hd.hasDerivAt (Icc_mem_nhds hl hr)

private theorem besselSubstitution (x : ℝ) (k : ℕ) :
    (-((x / 2) ^ 2)) ^ k = (-1 : ℝ) ^ k * x ^ (2 * k) / 2 ^ (2 * k) := by
  rw [← neg_one_mul ((x / 2) ^ 2), mul_pow, ← pow_mul, div_pow, mul_div_assoc]

theorem exercise_10_4_5 (x : ℝ) :
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 * k) /
      ((k.factorial : ℝ) ^ 2 * 2 ^ (2 * k))) (BesselJ0 x) ∧
    DifferentiableAt ℝ BesselJ0 x ∧
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      ((k.factorial : ℝ) * (k + 1).factorial * 2 ^ (2 * k + 1))) (BesselJ1 x) := by
  let z := fun y : ℝ => -((y / 2) ^ 2)
  have hsum (y : ℝ) : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * y ^ (2 * k) /
      ((k.factorial : ℝ) ^ 2 * 2 ^ (2 * k))) (besselSeries 0 (z y)) := by
    apply (besselSum 0 (z y)).congr_fun
    intro k
    simp only [z, besselTerm, besselSubstitution, Nat.add_zero]
    simp only [div_eq_mul_inv, sq, mul_inv_rev] <;> ring
  have he : BesselJ0 = besselSeries 0 ∘ z := funext fun y => (hsum y).tsum_eq
  have hz : HasDerivAt z (-(x / 2)) x := by
    apply (((hasDerivAt_id' x).div_const 2).fun_pow 2).neg.congr_deriv
    norm_num <;> ring
  have hd : HasDerivAt BesselJ0 (besselSeries 1 (z x) * -(x / 2)) x := by
    rw [he]
    exact (besselDerivative (z x)).comp x hz
  refine ⟨(hsum x).summable.hasSum.tendsto_sum_nat, hd.differentiableAt, ?_⟩
  rw [BesselJ1, hd.deriv, mul_neg, neg_neg]
  apply HasSum.tendsto_sum_nat
  apply ((besselSum 1 (z x)).mul_right (x / 2)).congr_fun
  intro k
  dsimp only [z, besselTerm]
  rw [besselSubstitution, pow_succ x (2 * k), pow_succ (2 : ℝ) (2 * k)]
  simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

abbrev BesselSeriesOfOrdersZeroAndOneOnTheRealLine := exercise_10_4_5

end Bruckner.ElementaryRealAnalysis.Chapter10
