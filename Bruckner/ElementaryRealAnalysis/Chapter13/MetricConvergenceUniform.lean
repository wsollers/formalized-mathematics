import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ContinuousMap.Compact

/-! Example 13.17 and Exercise 13.4.17. The ambient space is ℓ∞ indexed
by the interval itself: no continuity restriction is imposed on its members. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set
open scoped Topology ENNReal

abbrev IntervalBounded13 (a b : ℝ) := lp (fun _ : Icc a b => ℝ) ∞

variable {a b : ℝ}

theorem p833_l29 (f g : IntervalBounded13 a b) :
    dist f g = ⨆ t : Icc a b, |f t - g t| := by
  simp only [dist_eq_norm, lp.norm_eq_ciSup, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

abbrev SupremumDistanceOnAllBoundedFunctions := @p833_l29

theorem example_13_17 (u : ℕ → IntervalBounded13 a b) (f : IntervalBounded13 a b) :
    Tendsto u atTop (𝓝 f) ↔ TendstoUniformly (fun k t => u k t) f atTop := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with k hk
    intro t
    rw [dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at hk
    exact lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero (u k - f) t) hk
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with k hk
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
    intro t
    have ht := hk t
    rw [dist_comm, dist_eq_norm] at ht
    exact ht.le

abbrev BoundedFunctionLimitIffUniformLimit := @example_13_17

theorem p834_l04 (u : ℕ → IntervalBounded13 a b) (f : IntervalBounded13 a b) :
    Tendsto (fun k => ⨆ t : Icc a b, |u k t - f t|) atTop (𝓝 0) ↔
      TendstoUniformly (fun k t => u k t) f atTop := by
  simpa only [p833_l29] using (definition_13_15_iff u f).symm.trans (example_13_17 u f)

abbrev UniformConvergenceIffSupremumErrorVanishes := @p834_l04

def asBounded13 (f : C(Icc a b, ℝ)) : IntervalBounded13 a b :=
  ⟨fun t => f t, memℓp_infty (by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ContinuousMap.norm_coe_le_norm f t)⟩

theorem continuousUniform13 (u : ℕ → C(Icc a b, ℝ)) (f : C(Icc a b, ℝ)) :
    Tendsto u atTop (𝓝 f) ↔ TendstoUniformly (fun k t => u k t) f atTop := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with k hk
    intro t
    rw [dist_comm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hk
  · intro h ε hε
    filter_upwards [h ε hε] with k hk
    rw [dist_comm]
    exact (ContinuousMap.dist_lt_iff hε).mpr hk

def polynomialSpace13 (a b : ℝ) :=
  {f : IntervalBounded13 a b | ∃ P : Polynomial ℝ, ∀ t : Icc a b, f t = P.eval t.val}

theorem note_304 (u : ℕ → polynomialSpace13 a b) :
    (∃ f, Tendsto u atTop (𝓝 f)) ↔
      ∃ f : polynomialSpace13 a b, TendstoUniformly (fun k t => (u k).val t) f.val atTop :=
  exists_congr fun f => tendsto_subtype_rng.trans (example_13_17 _ f.val)

abbrev PolynomialSpaceConvergenceRequiresAPolynomialUniformLimit := @note_304

abbrev HalfInterval13 := Icc (0 : ℝ) (1 / 2)

def geometricSum13 (k : ℕ) : C(HalfInterval13, ℝ) :=
  ⟨fun t => ∑ j ∈ Finset.range (k + 2), t.val ^ j, by fun_prop⟩

def geometricLimit13 : C(HalfInterval13, ℝ) :=
  ⟨fun t => 1 / (1 - t.val), continuous_const.div
    (continuous_const.sub continuous_subtype_val) fun t => by linarith [t.property.2]⟩

def geometricPolynomial13 (k : ℕ) : polynomialSpace13 0 (1 / 2) :=
  ⟨asBounded13 (geometricSum13 k), ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ j,
    fun _ => Polynomial.eval_geom_sum.symm⟩

private theorem geometricBound13 (k : ℕ) (t : HalfInterval13) :
    dist (geometricLimit13 t) (geometricSum13 k t) ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := by
  have ht : 0 ≤ t.val := t.property.1
  have hb : t.val ≤ 1 / 2 := t.property.2
  have hd : 0 < 1 - t.val := by linarith
  have he : geometricLimit13 t - geometricSum13 k t = t.val ^ (k + 2) / (1 - t.val) := by
    apply (eq_div_iff hd.ne').mpr
    rw [sub_mul]
    change 1 / (1 - t.val) * (1 - t.val) -
      (∑ j ∈ Finset.range (k + 2), t.val ^ j) * (1 - t.val) = _
    rw [div_mul_cancel₀ _ hd.ne', geom_sum_mul_neg]
    ring
  rw [Real.dist_eq, he, abs_of_nonneg (div_nonneg (pow_nonneg ht _) hd.le)]
  calc
    _ ≤ (1 / 2 : ℝ) ^ (k + 2) / (1 / 2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ ht hb _) (by norm_num) (by linarith)
    _ = _ := by ring

theorem p834_l17 :
    Tendsto geometricSum13 atTop (𝓝 geometricLimit13) ∧
    Tendsto (fun k => asBounded13 (geometricSum13 k)) atTop (𝓝 (asBounded13 geometricLimit13)) := by
  have ht : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simpa only [Function.comp_def, mul_zero] using (h.comp (tendsto_add_atTop_nat 2)).const_mul 2
  have hu : TendstoUniformly (fun k t => geometricSum13 k t) geometricLimit13 atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [ht.eventually_lt_const hε] with k hk
    exact fun t => (geometricBound13 k t).trans_lt hk
  exact ⟨(continuousUniform13 _ _).mpr hu, (example_13_17 _ _).mpr hu⟩

abbrev GeometricPolynomialsConvergeInBothAmbientSpaces := p834_l17

theorem p834_l40 : asBounded13 geometricLimit13 ∉ polynomialSpace13 0 (1 / 2) := by
  rintro ⟨P, hP⟩
  have hid : (1 - Polynomial.X) * P = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Icc_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).mono ?_
    intro x hx
    have hx' : 1 / (1 - x) = P.eval x := hP ⟨x, hx⟩
    have hn : 1 - x ≠ 0 := by linarith [hx.2]
    change Polynomial.eval x ((1 - Polynomial.X) * P) = Polynomial.eval x 1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [← hx', mul_one_div, div_self hn]
  have h := congrArg (Polynomial.eval (1 : ℝ)) hid
  simp at h

abbrev GeometricLimitCannotBePolynomial := p834_l40

theorem exercise_13_4_17 :
    TendstoUniformly (fun k t => (geometricPolynomial13 k).val t) geometricLimit13 atTop ∧
      ¬ ∃ f, Tendsto geometricPolynomial13 atTop (𝓝 f) :=
  ⟨(continuousUniform13 _ _).mp p834_l17.1,
    fun h => p834_l40 ((p834_l10 (u := geometricPolynomial13) p834_l17.2).mp h)⟩

abbrev UniformPolynomialSequenceWithoutPolynomialSpaceLimit := exercise_13_4_17

end Bruckner.ElementaryRealAnalysis.Chapter13
