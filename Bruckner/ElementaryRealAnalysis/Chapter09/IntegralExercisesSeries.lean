import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionExamples
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTestsSine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §9.5, series exercises. Sine frequencies start at one, exponential
powers at zero. The exponential integral is oriented, also when `a < 0`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter MeasureTheory
open scoped Topology Real

private theorem integratedSineTerm (k : ℕ) :
    (∫ x in (0 : ℝ)..π, SinePowerTerm 2 k x) =
      (1 - (-1 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) ^ 3 := by
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  have hcos : Real.cos (((k : ℝ) + 1) * π) = (-1 : ℝ) ^ (k + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.cos_nat_mul_pi (k + 1)
  unfold SinePowerTerm example_9_18_terms Chapter03.Advanced.index
  rw [Real.rpow_two, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_left Real.sin hn, integral_sin, mul_zero,
    Real.cos_zero, hcos, smul_eq_mul]
  field_simp
  <;> ring

theorem exercise_9_5_2 :
    (∫ x in (0 : ℝ)..π, ∑' k : ℕ, Real.sin (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2) =
      ∑' k : ℕ, 2 / (2 * (k : ℝ) + 1) ^ 3 := by
  let A (k : ℕ) := ∫ x in (0 : ℝ)..π, SinePowerTerm 2 k x
  have hA (k : ℕ) : 0 ≤ A k := by
    have hs : (-1 : ℝ) ^ (k + 1) ≤ 1 := by
      simpa only [abs_neg_one_pow] using le_abs_self ((-1 : ℝ) ^ (k + 1))
    unfold A
    rw [integratedSineTerm]
    exact div_nonneg (sub_nonneg.mpr hs) (by positivity)
  have hi : HasSum A (∫ x in (0 : ℝ)..π, ∑' k, SinePowerTerm 2 k x) :=
    (hasSum_iff_tendsto_nat_of_nonneg hA _).mpr
      (((p577_l28 (by norm_num : (1 : ℝ) < 2)).2 0 π Real.pi_pos).2.2)
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro i j hij
    change 2 * i = 2 * j at hij
    omega
  have hz (n : ℕ) (hn : n ∉ range (fun k : ℕ => 2 * k)) : A n = 0 := by
    have hne : 2 * (n / 2) ≠ n := fun h => hn ⟨n / 2, h⟩
    have hm : n + 1 = 2 * (n / 2 + 1) := by omega
    unfold A
    rw [integratedSineTerm, hm, pow_mul]
    norm_num
  have hodd : HasSum (fun k : ℕ => 2 / (2 * (k : ℝ) + 1) ^ 3)
      (∫ x in (0 : ℝ)..π, ∑' k, SinePowerTerm 2 k x) := by
    apply ((hinj.hasSum_iff hz).mpr hi).congr_fun
    intro k
    have hs : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    change 2 / (2 * (k : ℝ) + 1) ^ 3 = A (2 * k)
    unfold A
    rw [integratedSineTerm, hs, Nat.cast_mul]
    norm_num
  simpa only [SinePowerTerm, example_9_18_terms, Chapter03.Advanced.index, Real.rpow_two]
    using hodd.tsum_eq.symm

abbrev IntegralOfSineSeriesEqualsOddCubeSum := exercise_9_5_2

private theorem exponentialMajorant {x a : ℝ} (hx : |x| ≤ a) (k : ℕ) :
    |x ^ k / (k.factorial : ℝ)| ≤ a ^ k / (k.factorial : ℝ) := by
  rw [abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx k) (Nat.cast_nonneg _)

theorem exercise_9_5_5_uniform (a : ℝ) :
    UniformSeriesOn (fun k x => x ^ k / (k.factorial : ℝ)) Real.exp (Icc (-a) a) := by
  have h := p577_l36 (D := Icc (-a) a) (F := fun k x => x ^ k / (k.factorial : ℝ))
    (fun k _ hx => exponentialMajorant (abs_le.mpr hx) k) (Chapter05.p318_l18 a).summable
  exact TendstoUniformlyOn.congr_right h.1 fun x _ => (Chapter05.p318_l18 x).tsum_eq

abbrev ExponentialSeriesUniformOnSymmetricIntervals := exercise_9_5_5_uniform

theorem exercise_9_5_5_not_uniform :
    ¬ ∃ f, UniformSeriesOn (fun k x => x ^ k / (k.factorial : ℝ)) f univ := by
  rintro ⟨f, hu⟩
  obtain ⟨N, hN⟩ := (definition_9_11_iff ..).mp hu.uniformCauchySeqOn 1 one_pos
  have h := hN (N + 1) (Nat.le_succ _) N le_rfl N (mem_univ _)
  simp only [FunctionPartialSum, p562_l05, Finset.sum_range_succ, add_sub_cancel_left] at h
  have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hpos : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  exact h.not_ge (((one_le_div hpos).mpr hfac).trans (le_abs_self _))

abbrev ExponentialSeriesNotUniformOnRealLine := exercise_9_5_5_not_uniform

theorem exercise_9_5_5_pointwise :
    PointwiseSeriesOn (fun k x => x ^ k / (k.factorial : ℝ)) Real.exp univ :=
  fun x _ => (Chapter05.p318_l18 x).tendsto_sum_nat

abbrev ExponentialSeriesPointwiseOnRealLine := exercise_9_5_5_pointwise

theorem exercise_9_5_5_integral (a : ℝ) :
    HasSum (fun k : ℕ => (a ^ (k + 1) - (-a) ^ (k + 1)) / ((k + 1).factorial : ℝ))
      (∫ x in -a..a, ∑' k : ℕ, x ^ k / (k.factorial : ℝ)) := by
  let F : ℕ → ℝ → ℝ := fun k x => x ^ k / (k.factorial : ℝ)
  have hi : HasSum (fun k => ∫ x in -a..a, F k x) (∫ x in -a..a, ∑' k, F k x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := F) (f := fun x => ∑' k, F k x) (fun k _ => |a| ^ k / (k.factorial : ℝ))
      (fun k => (show Continuous (F k) by unfold F; fun_prop).aestronglyMeasurable)
      (fun k => ?_) (Eventually.of_forall fun _ _ => (Chapter05.p318_l18 |a|).summable)
      intervalIntegrable_const
      (Eventually.of_forall fun x _ => (Chapter05.p318_l18 x).summable.hasSum)
    refine Eventually.of_forall fun x hx => ?_
    have h := uIoc_subset_uIcc hx
    have hx' : |x| ≤ |a| := abs_le.mpr
      ⟨(le_inf (neg_le_neg (le_abs_self a)) (neg_abs_le a)).trans h.1,
        h.2.trans (sup_le (neg_le_abs a) (le_abs_self a))⟩
    rw [Real.norm_eq_abs]
    exact exponentialMajorant hx' k
  apply hi.congr_fun
  intro k
  unfold F
  rw [intervalIntegral.integral_div, integral_pow, div_div, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]

abbrev IntegratedExponentialSeriesOnSymmetricInterval := exercise_9_5_5_integral

end Bruckner.ElementaryRealAnalysis.Chapter09
