import Copson.MetricSpaces.Chapter01.Limits
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The end of printed page 3 is missing from our scan. These statements follow the
publisher's excerpt of the same page.
-/

noncomputable section
open Filter Set Topology
namespace Copson.MetricSpaces.Chapter01

/-- Convergence in mean of order 2. -/
def p007_l26 {a b : ℝ} (ordered : a ≤ b) (functions : ℕ → C(Icc a b, ℝ))
    (limit : C(Icc a b, ℝ)) : Prop :=
  Tendsto (fun n => p007_l23 ordered (functions n) limit) atTop (𝓝 0)
abbrev ConvergesInMeanSquare := @p007_l26

theorem p007_l28 {a b : ℝ} (ordered : a ≤ b) {functions : ℕ → C(Icc a b, ℝ)}
    {limit : C(Icc a b, ℝ)}
    (uniform : TendstoUniformly (fun n t => functions n t) limit atTop) :
    p007_l26 ordered functions limit := by
  have small : Tendsto (fun n => dist (functions n) limit) atTop (𝓝 0) :=
    (p007_l19 functions limit).mp uniform
  have bound : Tendsto (fun n => Real.sqrt (dist (functions n) limit ^ 2 * |b - a|))
      atTop (𝓝 0) := by
    simpa using ((small.pow 2).mul_const |b - a|).sqrt
  refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => Real.sqrt_le_sqrt ?_) bound
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have pointwise := ContinuousMap.dist_apply_le_dist (f := functions n) (g := limit)
    (Set.projIcc a b ordered t)
  rw [Real.dist_eq] at pointwise
  exact pow_le_pow_left₀ (abs_nonneg _) pointwise 2
abbrev UniformConvergenceInMeanSquare := @p007_l28

/-- The book's `nt / (1 + n²t²)`, for `n = 1, 2, …`. -/
def travellingBump (n : ℕ) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun t := ((n : ℝ) + 1) * t / (1 + ((n : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2)
  continuous_toFun := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    positivity

lemma travellingBump_nonneg (n : ℕ) (t : Icc (0 : ℝ) 1) : 0 ≤ travellingBump n t := by
  have := t.2.1
  change 0 ≤ ((n : ℝ) + 1) * t / (1 + ((n : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2)
  positivity

lemma travellingBump_le_one (n : ℕ) (t : Icc (0 : ℝ) 1) : travellingBump n t ≤ 1 := by
  change ((n : ℝ) + 1) * t / (1 + ((n : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2) ≤ 1
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (((n : ℝ) + 1) * t - 1), sq_nonneg (((n : ℝ) + 1) * t)]

lemma travellingBump_pointwise (t : Icc (0 : ℝ) 1) :
    Tendsto (fun n => travellingBump n t) atTop (𝓝 0) := by
  rcases t.2.1.eq_or_lt with zero | positive
  · refine tendsto_const_nhds.congr fun n => ?_
    change 0 = ((n : ℝ) + 1) * t / (1 + ((n : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2)
    rw [← zero]; simp
  · have bound : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (1 / (t : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (1 / (t : ℝ))
    refine squeeze_zero (fun n => travellingBump_nonneg n t) (fun n => ?_) bound
    change ((n : ℝ) + 1) * t / (1 + ((n : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2) ≤ _
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem p007_l30 : p007_l26 zero_le_one travellingBump 0 := by
  have integrals : Tendsto (fun n => ∫ t in (0 : ℝ)..1,
      |travellingBump n (Set.projIcc 0 1 zero_le_one t) -
        (0 : C(Icc (0 : ℝ) 1, ℝ)) (Set.projIcc 0 1 zero_le_one t)| ^ 2)
      atTop (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 1) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
      exact ((((travellingBump n).continuous.comp continuous_projIcc).sub
        ((0 : C(Icc (0 : ℝ) 1, ℝ)).continuous.comp continuous_projIcc)).abs).pow 2
    · refine Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_
      have low := travellingBump_nonneg n (Set.projIcc 0 1 zero_le_one t)
      have high := travellingBump_le_one n (Set.projIcc 0 1 zero_le_one t)
      rw [ContinuousMap.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ low high
    · refine Eventually.of_forall fun t _ => ?_
      simpa using ((travellingBump_pointwise (Set.projIcc 0 1 zero_le_one t)).abs).pow 2
  have roots := integrals.sqrt
  simpa [p007_l26, p007_l23] using roots
abbrev BumpConvergesInMeanSquare := p007_l30

theorem p007_l30_not_uniform :
    ¬ ∃ limit : Icc (0 : ℝ) 1 → ℝ,
      TendstoUniformly (fun n t => travellingBump n t) limit atTop := by
  rintro ⟨limit, uniform⟩
  have zero (t) : limit t = 0 :=
    tendsto_nhds_unique (uniform.tendsto_at t) (travellingBump_pointwise t)
  obtain ⟨n, close⟩ :=
    (Metric.tendstoUniformly_iff.mp uniform (1 / 2) (by norm_num)).exists
  have inside : 1 / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
  have peak : travellingBump n ⟨_, inside⟩ = 1 / 2 := by
    change ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) /
      (1 + ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) ^ 2) = 1 / 2
    field_simp
    norm_num
  have contradiction := close ⟨_, inside⟩
  rw [zero, peak] at contradiction
  norm_num [Real.dist_eq] at contradiction
abbrev BumpNotUniform := p007_l30_not_uniform

end Copson.MetricSpaces.Chapter01
