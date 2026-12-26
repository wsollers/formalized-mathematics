import Tao.Analysis2.Chapter04.TrigonometricLaws
import Tao.Analysis2.Chapter04.IsolatedZeros
import Tao.Analysis2.Chapter04.PositiveExponentialRange

/-! Lemma 4.7.3 and Exercise 4.7.2, PDF 103–104. Isolate the
simple zero at the origin and use the addition formula to study
the signs of the trigonometric functions. -/

namespace Tao.Analysis2.Chapter04

open Set

theorem exercise_4_7_2 : ∃ c > 0, ∀ y ∈ Ioo (0 : ℝ) c, Real.sin y ≠ 0 := by
  obtain ⟨sineZero, cosineOne⟩ := theorem_4_7_2_e
  have derivative := (theorem_4_7_2_b 0).1
  rw [cosineOne] at derivative
  obtain ⟨c, positive, isolated⟩ := exercise_4_7_2_general derivative sineZero one_ne_zero
  refine ⟨c, positive, fun y inside => ?_⟩
  have distance : |0 - y| = y := by rw [zero_sub, abs_neg, abs_of_pos inside.1]
  exact isolated y (distance.symm ▸ inside.1) (distance.symm ▸ inside.2)

abbrev FirstSineZeroSeparated := exercise_4_7_2

/-- If cosine vanished at t > 0 then sine would vanish at 2t.
Since cosine starts at one, the intermediate value theorem now
precludes every nonpositive value on the positive half-line. -/
theorem p103_l33 (noSineZero : ∀ t : ℝ, 0 < t → Real.sin t ≠ 0) (x : ℝ) (positive : 0 < x) :
    0 < Real.cos x := by
  have noCosineZero (t : ℝ) (aboveZero : 0 < t) : Real.cos t ≠ 0 := by
    intro root
    apply noSineZero (t+t) (add_pos aboveZero aboveZero)
    rw [(theorem_4_7_2_d t t).2, root, mul_zero, zero_mul, zero_add]
  by_contra! nonpositive
  have initial : Real.cos 0 = 1 := theorem_4_7_2_e.2
  obtain ⟨t, inside, root⟩ := intermediateValueOnSegment positive.le p103_l16.2.1
    (.inr ⟨nonpositive, by rw [initial]; exact zero_le_one⟩)
  have aboveZero : 0 < t := inside.1.lt_of_ne (fun atZero => by
    rw [← atZero, initial] at root
    exact one_ne_zero root)
  exact noCosineZero t aboveZero root

abbrev PositiveCosineWithoutSineZeros := p103_l33

/-- On PDF 103 the increase near zero uses continuity of the derivative
cosine. The mean value theorem then gives increase on a whole interval. -/
lemma sineIncreasingNearZero : ∃ c > 0, StrictMonoOn Real.sin (Ioo (-c) c) := by
  have initial : 0 < Real.cos 0 := by rw [theorem_4_7_2_e.2]; exact zero_lt_one
  obtain ⟨c, positive, nearby⟩ := Metric.mem_nhds_iff.mp
    (p103_l16.2.1.continuousAt.eventually (lt_mem_nhds initial))
  refine ⟨c, positive, ?_⟩
  intro a left b right ordered
  obtain ⟨t, between, ratio⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos ordered
    p103_l16.1.continuousOn (fun y _ => (theorem_4_7_2_b y).1)
  have close : t ∈ Metric.ball (0 : ℝ) c := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨left.1.trans between.1, between.2.trans right.2⟩
  have slopePositive : 0 < Real.cos t := nearby close
  rwa [ratio, lt_div_iff₀ (sub_pos.mpr ordered), zero_mul, sub_pos] at slopePositive

theorem p103_l36 : ∃ c > 0, ∀ y ∈ Ioo (0 : ℝ) c, 0 < Real.sin y := by
  obtain ⟨c, positive, increasing⟩ := sineIncreasingNearZero
  have origin : (0 : ℝ) ∈ Ioo (-c) c := ⟨neg_lt_zero.mpr positive, positive⟩
  refine ⟨c, positive, fun y inside => ?_⟩
  have rises := increasing origin (show y ∈ Ioo (-c) c from
    ⟨origin.1.trans inside.1, inside.2⟩) inside.1
  rwa [theorem_4_7_2_e.1] at rises

abbrev SinePositiveNearZero := p103_l36

/-- Apply the intermediate value theorem between a small positive y
and x. Only the interval (0,x] must be free of sine zeros. -/
theorem p103_l37 {x : ℝ} (positive : 0 < x) (noRoot : ∀ t ∈ Ioc (0 : ℝ) x, Real.sin t ≠ 0) :
    0 < Real.sin x := by
  obtain ⟨c, radiusPositive, positiveNearZero⟩ := p103_l36
  obtain ⟨y, aboveZero, small⟩ := exists_between (lt_min radiusPositive positive)
  obtain ⟨belowRadius, belowX⟩ := lt_min_iff.mp small
  have leftPositive := positiveNearZero y ⟨aboveZero, belowRadius⟩
  by_contra! nonpositive
  obtain ⟨t, between, root⟩ := intermediateValueOnSegment belowX.le p103_l16.1
    (.inr ⟨nonpositive, leftPositive.le⟩)
  exact noRoot t ⟨aboveZero.trans_le between.1, between.2⟩ root

abbrev PositiveBeforeFirstSineZero := @p103_l37

end Tao.Analysis2.Chapter04
