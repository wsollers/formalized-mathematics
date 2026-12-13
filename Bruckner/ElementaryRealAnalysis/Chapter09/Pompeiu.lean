import Bruckner.ElementaryRealAnalysis.Chapter09.PompeiuSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! §9.7, PDF 607–608. Differentiate the forward series by taking the limit
of its secants. At a center, one summand suffices. Elsewhere the sum of the
derivatives either controls all secant tails or has arbitrarily large finite
partial sums. No uniform convergence of the derivatives is assumed. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set PompeiuKernel
open scoped Topology

noncomputable section

/-- The finite summand `(x - qₖ)^(-2/3) / (3 · 10ᵏ)`, with the signed root
taken before squaring. Used as a derivative only for `x ≠ q n`: at a center
the separate vertical-slope clause applies, not division by zero in `ℝ`. -/
def PompeiuRate (q : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  (1 / (3 * root (q n) x ^ 2)) / 10 ^ (n + 1)

variable {q : ℕ → ℝ} {x : ℝ}

namespace PompeiuKernel

theorem rate_nonneg (q : ℕ → ℝ) (x : ℝ) (n : ℕ) : 0 ≤ PompeiuRate q x n := by
  unfold PompeiuRate
  positivity

private theorem term_slope (q : ℕ → ℝ) (n : ℕ) (x y : ℝ) :
    slope (PompeiuTerm q n) x y = slope (root (q n)) x y / 10 ^ (n + 1) := by
  simp only [slope_def_field, PompeiuTerm, PompeiuTranslatedRoot, p607_l15, div_eq_mul_inv]
  ring

theorem term_vertical (q : ℕ → ℝ) (n : ℕ) :
    Tendsto (slope (PompeiuTerm q n) (q n)) (𝓝[≠] (q n)) atTop := by
  have hp : (0 : ℝ) < 10 ^ (n + 1) := by positivity
  refine ((exercise_9_7_1 (q n)).1.atTop_div_const hp).congr' ?_
  exact Eventually.of_forall fun y => (term_slope q n (q n) y).symm

theorem series_vertical (hq : PompeiuEnumeration q) (n : ℕ) :
    Tendsto (slope (PompeiuSeries q) (q n)) (𝓝[≠] (q n)) atTop := by
  refine tendsto_atTop_mono (fun y => ?_) (term_vertical q n)
  exact le_hasSum (slope_sum hq (q n) y) n (fun i _ => slope_nonneg q i (q n) y)

theorem term_deriv (hx : x ∉ range q) (n : ℕ) :
    HasDerivAt (PompeiuTerm q n) (PompeiuRate q x n) x := by
  have hd := (exercise_9_7_1 (q n)).2 x (fun h => hx ⟨n, h.symm⟩)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).div_const (10 ^ (n + 1))).congr' ?_
  exact Eventually.of_forall fun y => (term_slope q n x y).symm

private theorem term_bound_slope (hx : x ∉ range q) {y : ℝ} (hy : y ≠ x) (n : ℕ) :
    ‖slope (PompeiuTerm q n) x y‖ ≤ 4 * PompeiuRate q x n := by
  have hn : x ≠ q n := fun h => hx ⟨n, h.symm⟩
  have hp : (0 : ℝ) ≤ 10 ^ (n + 1) := by positivity
  rw [term_slope, norm_div, Real.norm_of_nonneg hp, PompeiuRate, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (root_slope_bound hn hy) hp

theorem finite_deriv (hq : PompeiuEnumeration q) (hx : x ∉ range q)
    (hs : Summable (PompeiuRate q x)) :
    HasDerivAt (PompeiuSeries q) (∑' n, PompeiuRate q x n) x := by
  have ht : Tendsto (fun y => ∑' n, slope (PompeiuTerm q n) x y)
      (𝓝[≠] x) (𝓝 (∑' n, PompeiuRate q x n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun y n => slope (PompeiuTerm q n) x y) (g := PompeiuRate q x)
      (hs.mul_left 4) (fun n => hasDerivAt_iff_tendsto_slope.mp (term_deriv hx n)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact term_bound_slope hx (show y ≠ x from hy)
  exact hasDerivAt_iff_tendsto_slope.mpr
    (ht.congr' (Eventually.of_forall fun y => (slope_sum hq x y).tsum_eq))

theorem infinite_deriv (hq : PompeiuEnumeration q) (hx : x ∉ range q)
    (hs : Tendsto (fun N => ∑ n ∈ Finset.range N, PompeiuRate q x n) atTop atTop) :
    Tendsto (slope (PompeiuSeries q) x) (𝓝[≠] x) atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := (hs.eventually_gt_atTop B).exists
  have ht : Tendsto (fun y => ∑ n ∈ Finset.range N, slope (PompeiuTerm q n) x y)
      (𝓝[≠] x) (𝓝 (∑ n ∈ Finset.range N, PompeiuRate q x n)) :=
    tendsto_finsetSum (Finset.range N) fun n _ =>
      hasDerivAt_iff_tendsto_slope.mp (term_deriv hx n)
  filter_upwards [ht.eventually_const_lt hN] with y hy
  exact hy.le.trans (sum_le_hasSum (Finset.range N) (fun i _ => slope_nonneg q i x y)
    (slope_sum hq x y))

theorem first_rate (hq : PompeiuEnumeration q) (hx : x ∈ Icc (0 : ℝ) 1)
    (hne : x ∉ range q) : 1 / 3 / 10 ≤ PompeiuRate q x 0 := by
  have hc := (center_mem hq 0).1
  have hb : |root (q 0) x| ≤ 1 := by
    apply root_abs_le le_rfl
    exact abs_le.mpr ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.1]⟩
  have hn : x ≠ q 0 := fun h => hne ⟨0, h.symm⟩
  have hp : 0 < 3 * root (q 0) x ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (root_ne hn))
  have hu : 3 * root (q 0) x ^ 2 ≤ 3 := by
    linarith [(sq_le_one_iff_abs_le_one _).mpr hb]
  rw [PompeiuRate, Nat.zero_add, pow_one]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one hp hu) (by norm_num)

end PompeiuKernel

/-- The derivative series in all three cases: a vertical summand, an ordinary
sum of finite derivatives, or divergence of the finite derivatives to `+∞`. -/
theorem exercise_9_7_4 (hq : PompeiuEnumeration q) (x : ℝ) :
    (∃ n, x = q n ∧ Tendsto (slope (PompeiuTerm q n) x) (𝓝[≠] x) atTop ∧
      Tendsto (slope (PompeiuSeries q) x) (𝓝[≠] x) atTop) ∨
    (x ∉ range q ∧ (∀ n, HasDerivAt (PompeiuTerm q n) (PompeiuRate q x n) x) ∧
      ((Summable (PompeiuRate q x) ∧
        Tendsto (fun N => ∑ n ∈ Finset.range N, PompeiuRate q x n) atTop
          (𝓝 (∑' n, PompeiuRate q x n)) ∧
        HasDerivAt (PompeiuSeries q) (∑' n, PompeiuRate q x n) x) ∨
       (Tendsto (fun N => ∑ n ∈ Finset.range N, PompeiuRate q x n) atTop atTop ∧
        Tendsto (slope (PompeiuSeries q) x) (𝓝[≠] x) atTop))) := by
  by_cases hx : x ∈ range q
  · obtain ⟨n, rfl⟩ := hx
    exact Or.inl ⟨n, rfl, term_vertical q n, series_vertical hq n⟩
  refine Or.inr ⟨hx, term_deriv hx, ?_⟩
  by_cases hs : Summable (PompeiuRate q x)
  · exact Or.inl ⟨hs, hs.hasSum.tendsto_sum_nat, finite_deriv hq hx hs⟩
  · have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg (rate_nonneg q x)).mp hs
    exact Or.inr ⟨hd, infinite_deriv hq hx hd⟩

abbrev PompeiuDerivativeSeriesAtEveryReal := @exercise_9_7_4

/-- Corollary 9.38 already fails its first hypothesis: the summand centered
at `1/2` has no finite derivative at this interior point. -/
theorem exercise_9_7_4_obstruction (hq : PompeiuEnumeration q) :
    ¬ ∀ n, DifferentiableOn ℝ (PompeiuTerm q n) (Icc (0 : ℝ) 1) := by
  intro hd
  have hc : (1 / 2 : ℝ) ∈ range q := by
    rw [show range q = Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints from hq]
    exact ⟨⟨by norm_num, by norm_num⟩, (1 / 2 : ℚ), by norm_num⟩
  obtain ⟨n, hn⟩ := hc
  have hi : Icc (0 : ℝ) 1 ∈ 𝓝 (q n) := by
    rw [hn]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop (term_vertical q n) _
    (hasDerivAt_iff_tendsto_slope.mp ((hd n).differentiableAt hi).hasDerivAt)

abbrev PompeiuFailsTermwiseDifferentiabilityHypothesis := @exercise_9_7_4_obstruction

theorem exercise_9_7_5 (hq : PompeiuEnumeration q) :
    ∀ x ∈ Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints,
      Tendsto (slope (PompeiuSeries q) x) (𝓝[≠] x) atTop := by
  rw [← show range q = Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints from hq]
  rintro _ ⟨n, rfl⟩
  exact series_vertical hq n

abbrev PompeiuInfiniteDerivativeAtRationals := @exercise_9_7_5

theorem exercise_9_7_11 (hq : PompeiuEnumeration q) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      (∃ d : ℝ, γ ≤ d ∧ HasDerivAt (PompeiuSeries q) d x) ∨
      Tendsto (slope (PompeiuSeries q) x) (𝓝[≠] x) atTop := by
  refine ⟨1 / 3 / 10, by norm_num, ?_⟩
  intro x hx
  rcases exercise_9_7_4 hq x with ⟨_, _, _, ht⟩ | ⟨hne, _, ⟨hs, _, hd⟩ | ⟨_, ht⟩⟩
  · exact Or.inr ht
  · exact Or.inl ⟨_, (first_rate hq hx hne).trans
      (hs.le_tsum 0 (fun i _ => rate_nonneg q x i)), hd⟩
  · exact Or.inr ht

abbrev PompeiuDerivativeBoundedBelowByAPositiveConstant := @exercise_9_7_11

theorem pompeiuData {q : ℕ → ℝ} (hq : PompeiuEnumeration q) :
    Continuous (PompeiuSeries q) ∧ StrictMono (PompeiuSeries q) ∧
    (∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      (∃ d : ℝ, γ ≤ d ∧ HasDerivAt (PompeiuSeries q) d x) ∨
      Tendsto (slope (PompeiuSeries q) x) (𝓝[≠] x) atTop) ∧
    ∀ n, Tendsto (slope (PompeiuSeries q) (q n)) (𝓝[≠] (q n)) atTop :=
  ⟨continuous_series hq, strictMono_series hq, exercise_9_7_11 hq,
    fun n => exercise_9_7_5 hq _ (center_mem hq n)⟩

abbrev PompeiuForwardSeriesData := @pompeiuData

end

end Bruckner.ElementaryRealAnalysis.Chapter09
