import Hunter.AnIntroductionToRealAnalysis.Chapter06.Differentiation
import Hunter.AnIntroductionToRealAnalysis.Chapter06.Factorials
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set
open scoped Nat ENNReal Polynomial ContDiff

def p086_l45 := value expCoeff 0
abbrev SeriesExp := p086_l45

theorem p086_l58 : SeriesExp = Real.exp :=
  funext fun x => (exp_hasSum x).tsum_eq

abbrev SeriesDefinesRealExp := p086_l58

theorem p086_l52 : diffCoeff expCoeff = expCoeff ∧ SeriesExp 0 = 1 ∧
    (∀ x, HasDerivAt SeriesExp (SeriesExp x) x) ∧ ContDiff ℝ ∞ SeriesExp := by
  have hd : diffCoeff expCoeff = expCoeff := by
    funext n
    rw [diffCoeff, expCoeff, expCoeff, Nat.factorial_succ]
    push_cast
    field_simp
  have h0 : SeriesExp 0 = 1 := by
    have h := tendsto_nhds_unique (represents_value expCoeff 0 0 (by rw [example_6_8.1]; simp))
      (center_sum expCoeff 0)
    simpa [SeriesExp, p086_l45, expCoeff] using h
  have h (x : ℝ) : HasDerivAt SeriesExp (SeriesExp x) x := by
    have ht := (theorem_6_15 (represents_value expCoeff 0) (x := x)
      (by rw [example_6_8.1]; exact ENNReal.coe_lt_top)).1
    rw [hd] at ht
    exact ht
  refine ⟨hd, h0, h, contDiff_of_differentiable_iteratedDeriv fun k _ => ?_⟩
  intro x
  exact (theorem_6_16 (represents_value expCoeff 0) (by rw [example_6_8.1]; simp)).1
    (k + 1) k (Nat.lt_succ_self _) x (by rw [example_6_8.1]; exact edist_lt_top _ _)

abbrev ExponentialInitialData := p086_l52

lemma seriesExp_eq (x : ℝ) : SeriesExp x = ∑' n : ℕ, x ^ n / n ! := by
  unfold SeriesExp p086_l45 value
  apply tsum_congr
  intro n
  rw [p077_l07, expCoeff]
  ring

theorem p087_l22 (x y : ℝ) :
    SeriesExp x * SeriesExp y =
      ∑' j : ℕ, ∑' k : ℕ, (x ^ j / j !) * (y ^ k / k !) ∧
    SeriesExp x * SeriesExp y =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), (x ^ k / k !) * (y ^ (n - k) / (n - k)!) := by
  rw [seriesExp_eq, seriesExp_eq]
  constructor
  · simp_rw [tsum_mul_left, tsum_mul_right]
  · exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (NormedSpace.norm_expSeries_div_summable x) (NormedSpace.norm_expSeries_div_summable y)

abbrev AbsoluteProductRegrouping := p087_l22

theorem p087_l42 (x y : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (x ^ k / k !) * (y ^ (n - k) / (n - k)!)) =
      (x + y) ^ n / n ! := by
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (n.choose k : ℝ) * k ! * (n - k)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  field_simp
  <;> linear_combination -(x ^ k * y ^ (n - k)) * he

abbrev BinomialConvolution := p087_l42

theorem proposition_6_18 (x y : ℝ) : SeriesExp x * SeriesExp y = SeriesExp (x + y) := by
  rw [(p087_l22 x y).2, seriesExp_eq]
  exact tsum_congr (p087_l42 x y)

abbrev ExponentialAddition := proposition_6_18

theorem p087_l65 (x : ℝ) : SeriesExp (-x) = 1 / SeriesExp x ∧ 0 < SeriesExp x := by
  have h : SeriesExp (-x) * SeriesExp x = 1 := by
    rw [proposition_6_18, neg_add_cancel, p086_l52.2.1]
  have hp : 0 < SeriesExp x := by
    have he : SeriesExp x = SeriesExp (x / 2) ^ 2 := by
      rw [sq, proposition_6_18, add_halves]
    exact lt_of_le_of_ne (by rw [he]; exact sq_nonneg _) (by intro hz; rw [← hz] at h; simp at h)
  exact ⟨(eq_div_iff hp.ne').mpr h, hp⟩

abbrev ExponentialReciprocalPositive := p087_l65

theorem p087_l78 {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k / k ! < SeriesExp x := by
  rw [p086_l58]
  have h := Real.sum_le_exp_of_nonneg hx.le (k + 1 + 1)
  rw [Finset.sum_range_succ] at h
  have hs : x ^ k / k ! ≤ ∑ j ∈ Finset.range (k + 1), x ^ j / j ! :=
    Finset.single_le_sum (f := fun j => x ^ j / j !) (by intros; positivity)
      (Finset.self_mem_range_succ k)
  exact lt_of_lt_of_le (lt_add_of_le_of_pos hs (by positivity)) h

abbrev EveryPositiveTermStrictlySmaller := @p087_l78

theorem p088_l03 {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < x ^ n / SeriesExp x ∧ x ^ n / SeriesExp x < ((n + 1)! : ℝ) / x := by
  have hp := (p087_l65 x).2
  refine ⟨by positivity, ?_⟩
  have ht := (div_lt_iff₀ (by positivity : 0 < ((n + 1)! : ℝ))).mp (p087_l78 hx (n + 1))
  rw [div_lt_div_iff₀ hp hx, ← pow_succ, mul_comm _ (SeriesExp x)]
  exact ht

abbrev ExponentialQuotientBound := @p088_l03

theorem proposition_6_19 (n : ℕ) :
    Tendsto (fun x => x ^ n / SeriesExp x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := ((n + 1)! : ℝ))).div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using (p088_l03 hx n).1.le
  · filter_upwards [eventually_gt_atTop 0] with x hx using (p088_l03 hx n).2.le

abbrev ExponentialDominatesPowers := proposition_6_19

theorem p089_l37 (p : ℝ[X]) :
    Tendsto (fun x => p.eval x / SeriesExp x) atTop (𝓝 0) := by
  rw [p086_l58]
  exact p.tendsto_div_exp_atTop

abbrev ExponentialDominatesPolynomials := p089_l37

theorem p088_l20 {f : ℝ → ℝ} (hf : Differentiable ℝ f) (he : deriv f = f) (x : ℝ) :
    HasDerivAt (fun y => f y / SeriesExp y) 0 x := by
  have h := (hf x).hasDerivAt.div (p086_l52.2.2.1 x) (p087_l65 x).2.ne'
  simpa [he,Pi.div_def] using! h

abbrev QuotientDerivativeVanishes := @p088_l20

theorem proposition_6_20 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (he : deriv f = f) (h0 : f 0 = 1) : f = SeriesExp := by
  obtain ⟨k, h⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero isPreconnected_univ
    (f := fun y => f y / SeriesExp y)
    (fun x _ => (p088_l20 hf he x).differentiableAt.differentiableWithinAt)
    (fun {x} _ => (p088_l20 hf he x).deriv)
  have hk := h 0 (mem_univ _)
  rw [h0, p086_l52.2.1, div_one] at hk
  funext x
  exact (div_eq_one_iff_eq (p087_l65 x).2.ne').mp ((h x (mem_univ _)).trans hk.symm)

abbrev ExponentialSolutionUnique := @proposition_6_20

theorem p088_l33 : Function.LeftInverse Real.log SeriesExp ∧
    ∀ x ∈ Ioi (0 : ℝ), SeriesExp (Real.log x) = x := by
  rw [p086_l58]
  exact ⟨Real.log_exp, fun _ hx => Real.exp_log hx⟩

abbrev LogInvertsSeriesExponential := p088_l33

end Hunter.AnIntroductionToRealAnalysis.Chapter06
