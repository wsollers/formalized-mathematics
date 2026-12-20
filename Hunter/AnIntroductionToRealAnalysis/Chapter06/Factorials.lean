import Hunter.AnIntroductionToRealAnalysis.Chapter06.Boundary
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Chapter05
open scoped Nat ENNReal NNReal

def expCoeff (n : ℕ) : ℝ := 1 / n !
def growing (n : ℕ) : ℝ := n !

theorem p081_l50_counterexample : Terms expCoeff 0 2 2 ≠ (1 / 2 : ℝ) * 2 := by
  norm_num [p077_l07, expCoeff, Nat.factorial]

abbrev MissingExponentialSquare := p081_l50_counterexample

theorem p081_l89_counterexample : Terms growing 0 2 2 ≠ (2 : ℝ) * 2 := by
  norm_num [p077_l07, expCoeff, growing, Nat.factorial]

abbrev MissingFactorialSquare := p081_l89_counterexample

theorem p078_l03 (x : ℝ) :
    Prefix (Terms (fun _ => 1) 0) 5 x = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 ∧
    Prefix (Terms expCoeff 0) 5 x = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ∧
    Prefix (Terms growing 0) 5 x = 1 + x + 2 * x ^ 2 + 6 * x ^ 3 + 24 * x ^ 4 ∧
    Prefix (Terms logCoeff 1) 5 x =
      x - 1 - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3 - (x - 1) ^ 4 / 4 := by
  norm_num [Prefix, p069_l33, Finset.sum_range_succ, Terms, definition_6_1,
    expCoeff, growing, logCoeff, Nat.factorial]
  <;> repeat' first | constructor | ring

abbrev IntroductoryPolynomials := p078_l03

theorem p081_l50_corrected (x : ℝ) : Terms expCoeff 0 2 x = x ^ 2 / 2 := by
  norm_num [p077_l07, expCoeff, Nat.factorial]
  <;> ring

abbrev ExponentialQuadraticTerm := p081_l50_corrected

theorem p081_l89_corrected (x : ℝ) : Terms growing 0 2 x = 2 * x ^ 2 := by
  norm_num [p077_l07, growing, Nat.factorial]

abbrev FactorialQuadraticTerm := p081_l89_corrected

theorem p081_l08 (x : ℝ) : Prefix (Terms harmonicCoeff 0) 5 x =
    x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 := by
  norm_num [Prefix, p069_l33, Finset.sum_range_succ, Terms, definition_6_1, harmonicCoeff]
  <;> ring

abbrev HarmonicInitialPolynomial := p081_l08

theorem p081_l53 (n : ℕ) :
    |expCoeff n / expCoeff (n + 1)| = (n : ℝ) + 1 ∧
    |growing n / growing (n + 1)| = 1 / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < n ! := by positivity
  unfold expCoeff growing
  rw [Nat.factorial_succ]
  push_cast
  constructor <;> rw [abs_of_pos (by positivity)] <;> field_simp

abbrev FactorialQuotients := p081_l53

lemma exp_hasSum (x : ℝ) : HasSum (atPoint expCoeff 0 x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  unfold atPoint
  simpa [p077_l07, expCoeff, div_eq_mul_inv, mul_comm] using
    NormedSpace.expSeries_div_hasSum_exp x

theorem example_6_8 : radius expCoeff = ⊤ ∧
    ∀ x, Ordered (atPoint expCoeff 0 x) (Real.exp x) := by
  refine ⟨theorem_6_4 (by filter_upwards with n; unfold expCoeff; positivity) ?_,
    fun x => ordered_of_hasSum (exp_hasSum x)⟩
  unfold inverseRatio; simp only [fun n => (p081_l53 n).1]
  exact ENNReal.tendsto_ofReal_atTop.comp Chapter01.counting_tendsto

abbrev EntireExponentialSeries := example_6_8

def insertZeros (e : ℕ → ℕ) (b : ℕ → ℝ) := Function.extend e b (fun _ => 0)

lemma zero_off {e : ℕ → ℕ} {n : ℕ} (b : ℕ → ℝ) (h : n ∉ range e) :
    insertZeros e b n = 0 := Function.extend_apply' _ _ n h

lemma sparse_sum {e : ℕ → ℕ} (he : Function.Injective e) (b : ℕ → ℝ) {x s : ℝ} :
    HasSum (atPoint (insertZeros e b) 0 x) s ↔ HasSum (fun n => b n * x ^ e n) s := by
  rw [← he.hasSum_iff (f := atPoint (insertZeros e b) 0 x)
    (fun n hn => by simp [atPoint, p077_l07, zero_off b hn])]
  simp only [Function.comp_def, atPoint, p077_l07, insertZeros, he.extend_apply]

lemma entire_of_sums {a : ℕ → ℝ} {f : ℝ → ℝ} (h : ∀ x, HasSum (atPoint a 0 x) (f x)) :
    radius a = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  have ht := (p078_l56 (a := a) (c := 0) (y := r) ⟨_, ordered_of_hasSum (h r)⟩).2.2
  simpa using ht

def evenIndex (n : ℕ) := 2 * n
def oddIndex (n : ℕ) := 2 * n + 1
def signedFactorial (e : ℕ → ℕ) (n : ℕ) := (-1 : ℝ) ^ n / (e n)!

theorem p081_l66 (x : ℝ) :
    scalarPrefixes (fun n => signedFactorial evenIndex n * x ^ evenIndex n) 3 =
      1 - x ^ 2 / 2 + x ^ 4 / 24 ∧
    scalarPrefixes (fun n => signedFactorial oddIndex n * x ^ oddIndex n) 3 =
      x - x ^ 3 / 6 + x ^ 5 / 120 := by
  norm_num [scalarPrefixes, Finset.sum_range_succ, signedFactorial, evenIndex, oddIndex,
    Nat.factorial]
  <;> repeat' first | constructor | ring

abbrev TrigonometricPrefixes := p081_l66

theorem example_6_9 :
    radius (insertZeros evenIndex (signedFactorial evenIndex)) = ⊤ ∧
    ∀ x : ℝ, Ordered (fun n : ℕ => (-1) ^ n * x ^ (2 * n) / (2 * n)!) (Real.cos x) := by
  refine ⟨entire_of_sums (f := Real.cos) ?_, fun x => ordered_of_hasSum (Real.hasSum_cos x)⟩
  intro x
  apply (sparse_sum (e := evenIndex) (by intro i j h; unfold evenIndex at h; omega) _).mpr
  simpa only [signedFactorial, evenIndex, div_mul_eq_mul_div] using Real.hasSum_cos x

abbrev EntireCosineSeries := example_6_9

theorem example_6_10 :
    radius (insertZeros oddIndex (signedFactorial oddIndex)) = ⊤ ∧
    ∀ x : ℝ, Ordered (fun n : ℕ => (-1) ^ n * x ^ (2 * n + 1) / (2 * n + 1)!) (Real.sin x) := by
  refine ⟨entire_of_sums (f := Real.sin) ?_, fun x => ordered_of_hasSum (Real.hasSum_sin x)⟩
  intro x
  apply (sparse_sum (e := oddIndex) (by intro i j h; unfold oddIndex at h; omega) _).mpr
  simpa only [signedFactorial, oddIndex, div_mul_eq_mul_div] using Real.hasSum_sin x

abbrev EntireSineSeries := example_6_10

lemma growing_step (x : ℝ) (n : ℕ) :
    |Terms growing 0 (n + 1) x| = ((n : ℝ) + 1) * |x| * |Terms growing 0 n x| := by
  simp only [p077_l07, growing, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, abs_mul, abs_pow, pow_succ, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  ring

theorem p082_l30 {x : ℝ} (hx : x ≠ 0) :
    (∀ n : ℕ, 1 / |x| < n → |Terms growing 0 n x| < |Terms growing 0 (n + 1) x|) ∧
    Tendsto (fun n => |Terms growing 0 n x|) atTop atTop := by
  have hp := abs_pos.mpr hx
  have hn (n : ℕ) : 0 < |Terms growing 0 n x| := by
    rw [p077_l07, growing, abs_mul, abs_pow]; positivity
  constructor
  · intro n h
    rw [growing_step]
    exact lt_mul_of_one_lt_left (hn n) ((div_lt_iff₀ hp).mp (by linarith : 1 / |x| < (n : ℝ) + 1))
  · obtain ⟨M, hM, h⟩ := p095_l03 (u := atPoint growing 0 x) (q := 2) (by norm_num)
      (Eventually.of_forall fun n => abs_pos.mp (hn n)) (by
        filter_upwards [Chapter01.counting_tendsto.eventually (eventually_gt_atTop (2 / |x|))]
          with n hn'
        rw [ratio, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_div, lt_div_iff₀ (hn n)]
        change 2 * |Terms growing 0 n x| < |Terms growing 0 (n + 1) x|
        rw [growing_step]
        exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hn') (hn n))
    exact tendsto_atTop_mono' atTop h
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hM)

abbrev FactorialTermsEscape := @p082_l30

theorem example_6_11 : radius growing = 0 ∧ ConvergenceInterval growing 0 = {0} := by
  have hr : radius growing = 0 := by
    apply theorem_6_4 (by filter_upwards with n; unfold growing; positivity)
    unfold inverseRatio; simp only [fun n => (p081_l53 n).2]
    simpa [Chapter01.reciprocal, Chapter01.counting] using
      ENNReal.tendsto_ofReal Chapter01.reciprocal_tendsto
  exact ⟨hr, p079_l11 hr 0⟩

abbrev FactorialSeriesSingleton := example_6_11

end Hunter.AnIntroductionToRealAnalysis.Chapter06
