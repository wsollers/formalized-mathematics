import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTests
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Order.Filter.ENNReal

/-! §§10.1–10.2. A translation reduces the convergence questions to
Exercise 3.6.25. The radius alone does not prescribe either endpoint. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set FormalMultilinearSeries
open Chapter03 (OrderedSum PowerSeriesTerms PowerConverges PowerAbsolutely PowerRadius)
open scoped NNReal ENNReal Topology

abbrev definition_10_1 (a : ℕ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  PowerSeriesTerms a (x - c) k

abbrev CenteredTerms := definition_10_1

theorem p615_l08 (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    Chapter09.FunctionPartialSum (CenteredTerms a 0) n x =
      ∑ k ∈ Finset.range n, a k * x ^ k := by
  simp only [Chapter09.FunctionPartialSum, Chapter09.p562_l05, CenteredTerms,
    definition_10_1, PowerSeriesTerms, Chapter03.p193_l22, sub_zero]

abbrev ZeroCenteredPrefixesArePolynomials := p615_l08

abbrev p616_l23 (a : ℕ → ℝ) (c : ℝ) : Set ℝ :=
  {x | PowerConverges a (x - c)}

abbrev ConvergenceSet := p616_l23

theorem p616_l28 (a : ℕ → ℝ) (c : ℝ) :
    OrderedSum (fun k => CenteredTerms a c k c) (a 0) ∧ c ∈ ConvergenceSet a c := by
  have h : OrderedSum (PowerSeriesTerms a (c - c)) (a 0) := by
    rw [sub_self]
    exact (Chapter03.exercise_3_6_25_c a).1
  exact ⟨h, _, h⟩

abbrev CenterValueIsConstantCoefficient := p616_l28

abbrev p619_l09 (a : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun k : ℕ => ((‖a k‖₊ ^ (1 / (k : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop

abbrev RootGrowth := p619_l09

abbrev definition_10_7 := PowerRadius
abbrev SeriesRadius := definition_10_7

theorem definition_10_7_iff (a : ℕ → ℝ) :
    SeriesRadius a = (RootGrowth a)⁻¹ ∧
      (SeriesRadius a = ⊤ ↔ RootGrowth a = 0) ∧
      (SeriesRadius a = 0 ↔ RootGrowth a = ⊤) := by
  have h : SeriesRadius a = (RootGrowth a)⁻¹ := Chapter03.exercise_3_6_25_g a
  rw [h]
  exact ⟨rfl, ENNReal.inv_eq_top, ENNReal.inv_eq_zero⟩

abbrev RadiusByRootGrowthIncludingZeroAndInfinity := definition_10_7_iff

theorem p619_l14 (a : ℕ → ℝ) (c x : ℝ) :
    RootGrowth (fun k => CenteredTerms a c k x) = RootGrowth a * ENNReal.ofReal |x - c| := by
  have he : ENNReal.ofReal |x - c| = (‖x - c‖₊ : ℝ≥0∞) := by
    rw [← Real.norm_eq_abs, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  unfold RootGrowth p619_l09
  rw [he, mul_comm, ← ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]
  apply limsup_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
    nnnorm_mul, nnnorm_pow, NNReal.mul_rpow, one_div, NNReal.pow_rpow_inv_natCast _ hk.ne',
    ENNReal.coe_mul, mul_comm]

abbrev RootGrowthScalesByDistanceFromTheCenter := p619_l14

theorem p619_l22 (a : ℕ → ℝ) (c x : ℝ) :
    (RootGrowth a * ENNReal.ofReal |x - c| < 1 → PowerAbsolutely a (x - c)) ∧
    (1 < RootGrowth a * ENNReal.ofReal |x - c| → x ∉ ConvergenceSet a c) := by
  by_cases hx : x = c
  · subst x
    simp only [sub_self, abs_zero, ENNReal.ofReal_zero, mul_zero]
    refine ⟨fun _ => ?_, fun h => (not_lt_of_ge zero_le_one h).elim⟩
    have h : HasSum (fun k => |PowerSeriesTerms a 0 k|)
        (∑ k ∈ Finset.range 1, |PowerSeriesTerms a 0 k|) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      have hn : k ≠ 0 := by simpa using hk
      simp [PowerSeriesTerms, Chapter03.p193_l22, zero_pow hn]
    exact h.summable
  have hp := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hx))).ne'
  have hr : PowerRadius a = 1 / RootGrowth a := by
    rw [one_div]; exact (definition_10_7_iff a).1
  constructor
  · intro h
    apply Chapter03.powerAbsoluteInside
    rw [hr, ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top) (Or.inr hp), mul_comm]
    exact h
  · intro h hm
    have hl : PowerRadius a < ENNReal.ofReal |x - c| := by
      rw [hr, ENNReal.div_lt_iff (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top), mul_comm]
      exact h
    exact hl.not_ge (Chapter03.PowerConverges.le_radius hm)

abbrev PowerSeriesRootTestAwayFromTheBoundary := p619_l22

theorem p620_l21 (a : ℕ → ℂ) (c z : ℂ) :
    (ofScalars ℂ a).radius =
      (limsup (fun k : ℕ => ((‖a k‖₊ ^ (1 / (k : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop)⁻¹ ∧
    ((‖z - c‖₊ : ℝ≥0∞) < (ofScalars ℂ a).radius →
      (Summable fun k => ‖a k * (z - c) ^ k‖) ∧ Chapter03.ComplexPowerConverges a (z - c)) ∧
    ((ofScalars ℂ a).radius < (‖z - c‖₊ : ℝ≥0∞) →
      ¬ Chapter03.ComplexPowerConverges a (z - c)) := by
  refine ⟨?_, Chapter03.p193_l45_corrected a (z - c)⟩
  have hn (k : ℕ) : ‖ofScalars ℂ a k‖₊ = ‖a k‖₊ := by
    apply NNReal.eq
    exact ofScalars_norm ℂ a k
  have h := (ofScalars ℂ a).radius_inv_eq_limsup
  simp only [hn] at h
  rw [← h, inv_inv]

abbrev ComplexConvergenceDiskWithBoundaryUndecided := p620_l21

theorem p620_l38 (a : ℕ → ℝ) {c x : ℝ} (hr : SeriesRadius a = 0) (hx : x ≠ c) :
    RootGrowth (fun k => CenteredTerms a c k x) = ⊤ := by
  rw [p619_l14, (definition_10_7_iff a).2.2.mp hr,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hx))).ne']

abbrev ZeroRadiusGivesInfiniteRootGrowthAwayFromCenter := @p620_l38

theorem theorem_10_8 (a : ℕ → ℝ) (c : ℝ) :
    (SeriesRadius a = 0 → ConvergenceSet a c = {c}) ∧
    (SeriesRadius a = ⊤ → ∀ x, PowerAbsolutely a (x - c)) ∧
    (∀ x, ENNReal.ofReal |x - c| < SeriesRadius a → PowerAbsolutely a (x - c)) ∧
    (∀ x, SeriesRadius a < ENNReal.ofReal |x - c| → x ∉ ConvergenceSet a c) := by
  refine ⟨?_, ?_, fun _ h => Chapter03.powerAbsoluteInside h,
    fun _ h hx => h.not_ge (Chapter03.PowerConverges.le_radius hx)⟩
  · intro hr
    ext x
    refine ⟨fun hx => ?_, fun h => by rw [mem_singleton_iff.mp h]; exact (p616_l28 a c).2⟩
    have h : ENNReal.ofReal |x - c| ≤ 0 := (Chapter03.PowerConverges.le_radius hx).trans_eq hr
    exact mem_singleton_iff.mpr (sub_eq_zero.mp (abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp
      (le_antisymm h bot_le))))
  · intro hr x
    exact Chapter03.powerAbsoluteInside (lt_of_lt_of_eq ENNReal.ofReal_lt_top hr.symm)

abbrev CenterOnlyEntireOrConvergenceOffTheBoundary := theorem_10_8

abbrev p627_l17 (a : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  Chapter09.PointwiseSeriesOn (CenteredTerms a c) f D

abbrev RepresentsOn := p627_l17

theorem p627_l19 (a : ℕ → ℝ) (c : ℝ) :
    ∃ f, RepresentsOn a c f (ConvergenceSet a c) ∧
      RepresentsOn a c f (Metric.eball c (SeriesRadius a)) := by
  let f := fun x => limUnder atTop (fun n => Chapter09.FunctionPartialSum (CenteredTerms a c) n x)
  have hf : RepresentsOn a c f (ConvergenceSet a c) := fun _ hx => tendsto_nhds_limUnder hx
  refine ⟨f, hf, fun x hx => hf x ?_⟩
  rw [Metric.mem_eball, edist_dist, Real.dist_eq] at hx
  exact ((theorem_10_8 a c).2.2.1 x hx).converges

abbrev RepresentTheSeriesOnItsFullDomainAndInsideItsRadius := p627_l19

end Bruckner.ElementaryRealAnalysis.Chapter10
