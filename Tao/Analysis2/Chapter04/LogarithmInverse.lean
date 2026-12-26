import Tao.Analysis2.Chapter04.PositiveExponentialRange
import Tao.Analysis2.Chapter04.PowerSeriesIntegral

/-! Theorem 4.5.6(a–c) (PDF 93). Differentiate the logarithm on the
positive ray and integrate its derivative on a closed interval.
For products and reciprocals, use the exponential laws of Theorem 4.5.2
as suggested in Exercise 4.5.5. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

/-- The inverse derivative rule used here. For z near y, z ≠ y implies
g z ≠ g y. The slopes of f between g y and g z are therefore evaluated
along a punctured limit, and their reciprocals are the slopes of g. -/
lemma derivativeOfContinuousInverse {f g : ℝ → ℝ} {y d : ℝ}
    (inverse : ∀ᶠ z in 𝓝 y, f (g z) = z) (continuous : ContinuousAt g y)
    (derivative : HasDerivAt f d (g y)) (nonzero : d ≠ 0) :
    HasDerivAt g (1 / d) y := by
  have value := inverse.self_of_nhds
  have nearby := inverse.filter_mono (nhdsWithin_le_nhds (s := {y}ᶜ))
  have punctured : Tendsto g (𝓝[≠] y) (𝓝[≠] (g y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous.continuousWithinAt, ?_⟩
    filter_upwards [nearby, self_mem_nhdsWithin] with z identity distinct
    change g z ≠ g y
    intro equal
    exact distinct (identity.symm.trans ((congrArg f equal).trans value))
  have slopes := (hasDerivAt_iff_tendsto_slope.mp derivative).comp punctured
  rw [one_div, hasDerivAt_iff_tendsto_slope]
  apply (slopes.inv₀ nonzero).congr'
  filter_upwards [nearby] with z identity
  change (slope f (g y) (g z))⁻¹ = slope g y z
  rw [slope_def_field, slope_def_field, identity, value, inv_div]

theorem theorem_4_5_6_a_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt seriesLog (1 / y) y := by
  have derivative := theorem_4_5_2_b (seriesLog y)
  rw [seriesExpLog hy] at derivative
  refine derivativeOfContinuousInverse (f := seriesExp) ?_
    (p093_l35.1.continuousAt (Ioi_mem_nhds hy)) derivative hy.ne'
  filter_upwards [Ioi_mem_nhds hy] with z positive
  exact seriesExpLog positive

abbrev LogarithmDerivative := @theorem_4_5_6_a_derivative

theorem theorem_4_5_6_a {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Chapter03.RiemannArea (fun t => 1 / t) a b (seriesLog b - seriesLog a) := by
  have positive (t : ℝ) (inside : t ∈ Icc a b) : 0 < t := ha.trans_le inside.1
  have continuous : ContinuousOn (fun t : ℝ => 1 / t) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t inside => (positive t inside).ne')
  exact areaByPrimitive hab continuous
    (fun t inside => theorem_4_5_6_a_derivative (positive t inside))

abbrev LogarithmIntegral := @theorem_4_5_6_a

theorem theorem_4_5_6_b {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    seriesLog (x * y) = seriesLog x + seriesLog y := by
  have product : seriesExp (seriesLog x + seriesLog y) = x * y := by
    rw [theorem_4_5_2_d, seriesExpLog hx, seriesExpLog hy]
  rw [← product, seriesLogExp]

abbrev LogarithmOfProduct := @theorem_4_5_6_b

theorem theorem_4_5_6_c :
    seriesLog 1 = 0 ∧ ∀ x, 0 < x → seriesLog (1 / x) = -seriesLog x := by
  constructor
  · rw [← seriesExpZero, seriesLogExp]
  intro x positive
  have reciprocal : seriesExp (-seriesLog x) = 1 / x := by
    rw [(theorem_4_5_2_e.2 (seriesLog x)).2, seriesExpLog positive]
  rw [← reciprocal, seriesLogExp]

abbrev LogarithmOfOneAndReciprocal := theorem_4_5_6_c

theorem seriesLogBridge {y : ℝ} (hy : 0 < y) : seriesLog y = Real.log y := by
  apply seriesExpStrictMono.injective
  rw [seriesExpLog hy,seriesExpBridge,Real.exp_log hy]

end

end Tao.Analysis2.Chapter04
