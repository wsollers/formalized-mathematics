import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Bruckner.ElementaryRealAnalysis.Chapter09.PompeiuSeriesRoot
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! §9.7, PDF 606–607. Pompeiu's forward series converges uniformly on every
bounded interval, not on the entire real line. The pointwise sums and slopes
below are therefore available on both sides of the endpoints of `[0,1]`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set PompeiuKernel
open scoped Topology

noncomputable section

/-- Index `n` denotes the book's `k = n + 1`. Repetitions are harmless. -/
def PompeiuEnumeration (q : ℕ → ℝ) : Prop :=
  Set.range q = Set.Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints

abbrev p606_l19 := PompeiuEnumeration
abbrev EnumeratesUnitIntervalRationals := p606_l19

abbrev p607_l15 (q : ℕ → ℝ) (n : ℕ) := root (q n)
abbrev PompeiuTranslatedRoot := p607_l15

def PompeiuTerm (q : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  PompeiuTranslatedRoot q n x / 10 ^ (n + 1)

def PompeiuSeries (q : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, PompeiuTerm q n x

abbrev p606_l21 := PompeiuSeries
abbrev PompeiuForwardSum := p606_l21

variable {q : ℕ → ℝ}

namespace PompeiuKernel

theorem center_mem (hq : PompeiuEnumeration q) (n : ℕ) :
    q n ∈ Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints := by
  rw [← show range q = Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints from hq]
  exact mem_range_self n

theorem term_strictMono (q : ℕ → ℝ) (n : ℕ) : StrictMono (PompeiuTerm q n) :=
  fun _ _ h => div_lt_div_of_pos_right (root_strictMono (q n) h) (by positivity)

private theorem geometric (B : ℝ) : Summable (fun n : ℕ => B / 10 ^ (n + 1)) := by
  have h := summable_geometric_of_lt_one (show 0 ≤ (10 : ℝ)⁻¹ by norm_num) (by norm_num)
  simp_rw [div_eq_mul_inv, ← inv_pow, pow_succ]
  exact (h.mul_right (10 : ℝ)⁻¹).mul_left B

private theorem term_bound (hq : PompeiuEnumeration q) (a b : ℝ) (n : ℕ) (x : ℝ)
    (hx : x ∈ Icc a b) : ‖PompeiuTerm q n x‖ ≤ (|a| + |b| + 1) / 10 ^ (n + 1) := by
  have hc := (center_mem hq n).1
  have h : |x - q n| ≤ |a| + |b| + 1 := by
    apply abs_le.mpr
    constructor
    · linarith [hx.1, hc.2, neg_le_abs a, abs_nonneg b]
    · linarith [hx.2, hc.1, le_abs_self b, abs_nonneg a]
  rw [PompeiuTerm, Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 10 ^ (n + 1) by positivity)]
  exact div_le_div_of_nonneg_right (root_abs_le (by linarith [abs_nonneg a, abs_nonneg b]) h)
    (by positivity)

theorem summable_terms (hq : PompeiuEnumeration q) (x : ℝ) :
    Summable (fun n => PompeiuTerm q n x) :=
  (geometric (|x| + |x| + 1)).of_norm_bounded fun n =>
    term_bound hq x x n x ⟨le_rfl, le_rfl⟩

theorem uniform_interval (hq : PompeiuEnumeration q) (a b : ℝ) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, PompeiuTerm q n x)
      (PompeiuSeries q) atTop (Icc a b) :=
  tendstoUniformlyOn_tsum_nat (f := PompeiuTerm q) (geometric (|a| + |b| + 1))
    (term_bound hq a b)

theorem continuous_series (hq : PompeiuEnumeration q) : Continuous (PompeiuSeries q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : ContinuousOn (PompeiuSeries q) (Icc (x - 1) (x + 1)) := by
    refine (uniform_interval hq _ _).continuousOn (Frequently.of_forall fun N => ?_)
    exact continuousOn_finsetSum _ fun n _ =>
      ((root_continuous (q n)).div_const (10 ^ (n + 1))).continuousOn
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem strictMono_series (hq : PompeiuEnumeration q) : StrictMono (PompeiuSeries q) := by
  intro x y hxy
  exact (summable_terms hq x).tsum_lt_tsum (fun n => (term_strictMono q n hxy).le)
    (term_strictMono q 0 hxy) (summable_terms hq y)

theorem slope_sum (hq : PompeiuEnumeration q) (x y : ℝ) :
    HasSum (fun n => slope (PompeiuTerm q n) x y) (slope (PompeiuSeries q) x y) := by
  simp only [slope_def_field, PompeiuSeries]
  exact ((summable_terms hq y).hasSum.sub (summable_terms hq x).hasSum).div_const (y - x)

theorem slope_nonneg (q : ℕ → ℝ) (n : ℕ) (x y : ℝ) : 0 ≤ slope (PompeiuTerm q n) x y :=
  ((term_strictMono q n).monotone.monotoneOn univ).slope_nonneg (mem_univ x) (mem_univ y)

end PompeiuKernel

theorem exercise_9_7_2 (hq : PompeiuEnumeration q) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, PompeiuTerm q n x)
      (PompeiuSeries q) atTop (Icc (0 : ℝ) 1) :=
  uniform_interval hq 0 1

abbrev PompeiuUniformConvergenceOnUnitInterval := @exercise_9_7_2

/-- Why the domain matters in 9.7.2: the increment between consecutive
partial sums takes value one somewhere, however far out we start. -/
theorem exercise_9_7_2_unbounded (q : ℕ → ℝ) (F : ℝ → ℝ) :
    ¬ TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, PompeiuTerm q n x) F atTop := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp h (1 / 2) (by norm_num))
  let x : ℝ := q N + ((10 : ℝ) ^ (N + 1)) ^ 3
  have hr : root (q N) x = 10 ^ (N + 1) := by
    apply cube.injective
    change root (q N) x ^ 3 = ((10 : ℝ) ^ (N + 1)) ^ 3
    rw [root_cube]
    dsimp [x]
    ring
  have ht : PompeiuTerm q N x = 1 := by
    change root (q N) x / 10 ^ (N + 1) = 1
    rw [hr]
    exact div_self (by positivity)
  let S (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, PompeiuTerm q i x
  have he : dist (S (N + 1)) (S N) = 1 := by
    simp only [S, Real.dist_eq, Finset.sum_range_succ, add_sub_cancel_left, ht, abs_one]
  have hd := dist_triangle (S (N + 1)) (F x) (S N)
  rw [he, dist_comm _ (F x)] at hd
  have h₁ : dist (F x) (S (N + 1)) < 1 / 2 := hN _ (Nat.le_succ N) x
  have h₂ : dist (F x) (S N) < 1 / 2 := hN _ le_rfl x
  linarith

abbrev PompeiuNotUniformOnTheWholeRealLine := exercise_9_7_2_unbounded

theorem exercise_9_7_3 (hq : PompeiuEnumeration q) :
    ContinuousOn (PompeiuSeries q) (Icc (0 : ℝ) 1) :=
  (continuous_series hq).continuousOn

abbrev PompeiuContinuousOnUnitInterval := @exercise_9_7_3

end

end Bruckner.ElementaryRealAnalysis.Chapter09
