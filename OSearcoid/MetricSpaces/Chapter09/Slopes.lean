import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import OSearcoid.MetricSpaces.Chapter09.Growth
import OSearcoid.MetricSpaces.Chapter08.Staircase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Filter Bornology Chapter01 Chapter08
open scoped Topology

theorem p173_l38 (n : ℕ) (positive : 0 < n) :
    let a := 2 * dyadic n
    let b := hinge n
    a ∈ Segment ∧ b ∈ Segment ∧ b < a ∧ Staircase a = a ∧ Staircase b = dyadic n ∧
      a - b = dyadic n / Chapter08.slope n ∧
      (Staircase a - Staircase b) / (a-b) = Chapter08.slope n := by
  have size := slopePositive n
  have width := dyadicPositive n
  have cap : 2 * dyadic n ≤ 1 := by
    have below := dyadicDecreases.antitone (show 1 ≤ n from positive)
    norm_num [dyadic] at below
    unfold dyadic
    linarith
  have gap : 2 * dyadic n - hinge n = dyadic n / Chapter08.slope n := by
    rw [hinge, sub_eq_iff_eq_add, ← add_div, eq_div_iff size.ne']
    linarith [slopeScale n]
  have before : hinge n < 2 * dyadic n := sub_pos.mp (gap.trans_gt (div_pos width size))
  have after : dyadic n ≤ hinge n := (le_div_iff₀ size).mpr (by linarith [slopeScale n])
  have high := (p145_l35 positive (show 2 * dyadic n ∈ Icc (dyadic n) (2 * dyadic n)
    from ⟨by linarith, le_rfl⟩)).trans (bandEndpoints n).2
  have low := p145_l51 positive (show hinge n ∈ Icc (dyadic n) (hinge n) from ⟨after, le_rfl⟩)
  refine ⟨⟨by linarith, cap⟩, ⟨width.le.trans after, before.le.trans cap⟩, before,
    high, low, gap, ?_⟩
  rw [high, low, gap]
  field_simp
  <;> ring
abbrev StaircaseHingeAndUpperKnotRealizeTheBandSlope := p173_l38

theorem example_9_4_9 : UniformContinuousOn Staircase Segment ∧ ¬ hasConstantOn Staircase Segment := by
  refine ⟨p165_l29 isCompact_Icc p145_l56, ?_⟩
  rintro ⟨k, _, controls⟩
  obtain ⟨n, positive, large⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_gt_atTop (2*k)))).exists
  obtain ⟨first, second, order, _, _, _, ratio⟩ := p173_l38 n positive
  have estimate := controls _ first _ second
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr order)] at estimate
  have small := (div_le_iff₀ (sub_pos.mpr order)).mpr ((le_abs_self _).trans estimate)
  rw [ratio, Chapter08.slope] at small
  linarith
abbrev TheContinuousStaircaseIsUniformButNotLipschitz := example_9_4_9

variable {I : Set ℝ} {f derivative : ℝ → ℝ}

theorem derivativeControl (interval : OrdConnected I) (nondegenerate : I.Nontrivial)
    (regular : ∀ x ∈ I, HasDerivWithinAt f (derivative x) I x) {k : ℝ}
    (bound : controlsOn k f I) : ∀ x ∈ I, |derivative x| ≤ k := by
  have unique : UniqueDiffOn ℝ I := by
    obtain ⟨u, first, v, second, different⟩ := nondegenerate
    obtain ⟨a, left, b, right, order⟩ : ∃ a ∈ I, ∃ b ∈ I, a < b := by
      rcases lt_or_gt_of_ne different with before | after
      · exact ⟨u, first, v, second, before⟩
      exact ⟨v, second, u, first, after⟩
    exact uniqueDiffOn_convex (convex_iff_ordConnected.mpr interval)
      ((nonempty_Ioo.mpr order).mono
        (interior_maximal (Ioo_subset_Icc_self.trans (interval.out left right)) isOpen_Ioo))
  intro x member
  haveI : (𝓝[I \ {x}] x).NeBot := accPt_principal_iff_nhdsWithin.mp (unique x member).accPt
  apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp (regular x member)).abs
  filter_upwards [self_mem_nhdsWithin] with y inside
  have different : y ≠ x := inside.2
  rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr different))]
  simpa only [Real.dist_eq] using bound.2 y inside.1 x member

theorem p174_l12 (interval : OrdConnected I)
    (regular : ∀ x ∈ I, HasDerivWithinAt f (derivative x) I x)
    {k : ℝ} (positive : 0 < k) (bound : ∀ x ∈ I, |derivative x| ≤ k) : controlsOn k f I := by
  refine ⟨positive, fun x first y second => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_iff_ordConnected.mpr interval).norm_image_sub_le_of_norm_hasDerivWithin_le
    regular (by simpa only [Real.norm_eq_abs] using bound) second first
abbrev APositiveDerivativeBoundIsALipschitzConstant := @p174_l12

theorem theorem_9_5_1 (interval : OrdConnected I) (nondegenerate : I.Nontrivial)
    (regular : ∀ x ∈ I, HasDerivWithinAt f (derivative x) I x) :
    hasConstantOn f I ↔ IsBounded (derivative '' I) := by
  constructor
  · rintro ⟨k, bound⟩
    exact isBounded_iff_forall_norm_le.mpr ⟨k, forall_mem_image.mpr fun x member =>
      by simpa using derivativeControl interval nondegenerate regular bound x member⟩
  intro bounded
  obtain ⟨k, above, estimate⟩ := bounded.exists_pos_norm_le
  exact ⟨k, p174_l12 interval regular above fun x member =>
    by simpa using estimate _ (mem_image_of_mem _ member)⟩
abbrev IntervalLipschitzContinuityExactlyWhenTheDerivativeIsBounded := @theorem_9_5_1

theorem p174_l17_counterexample :
    (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => -(t^2)) (-(2*x)) (Ici 0) x) ∧
    ¬ IsBounded ((fun x : ℝ => -(2*x)) '' Ici 0) ∧
    ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), (-(b^2) - -(a^2)) / (b-a) ≤ 0 := by
  refine ⟨fun x _ => by simpa using! (hasDerivAt_pow 2 x).neg.hasDerivWithinAt, ?_, ?_⟩
  · intro bounded
    obtain ⟨C, positive, upper⟩ := bounded.exists_pos_norm_le
    have impossible := upper _ (mem_image_of_mem _ (show C ∈ Ici (0:ℝ) from positive.le))
    simp only [norm_neg, Real.norm_eq_abs] at impossible
    linarith [le_abs_self (2*C)]
  intro a first b second
  by_cases same : b = a
  · simp [same]
  rw [show (-(b^2) - -(a^2)) / (b-a) = -(a+b) by field_simp [sub_ne_zero.mpr same]; ring]
  exact neg_nonpos.mpr (add_nonneg first second)
abbrev UnboundedNegativeDerivativesNeedNotGivePositiveSecants := p174_l17_counterexample

-- The slope is in absolute value because of Errata OSearcoid-023.
theorem p174_l17_absolute (interval : OrdConnected I) (nondegenerate : I.Nontrivial)
    (regular : ∀ x ∈ I, HasDerivWithinAt f (derivative x) I x)
    (unbounded : ¬ IsBounded (derivative '' I)) {r : ℝ} (positive : 0 < r) :
    ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ r < |(f b - f a) / (b-a)| := by
  by_contra! small
  apply unbounded
  refine (theorem_9_5_1 interval nondegenerate regular).mp ⟨r, positive, fun b second a first => ?_⟩
  by_cases same : a = b
  · simp [same]
  have estimate := small a first b second same
  rwa [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm same))), ← Real.dist_eq,
    ← Real.dist_eq] at estimate
abbrev UnboundedDerivativesForceArbitrarilyLargeAbsoluteSecants := @p174_l17_absolute

theorem p174_l23 :
    (∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt semicircle (deriv semicircle x) x) ∧
    ContinuousOn (deriv semicircle) (Ico 0 1) := by
  have radicand (x : ℝ) (member : x ∈ Ico (0:ℝ) 1) : 0 < 1 - x^2 := by
    nlinarith [member.1, member.2]
  have regular (x : ℝ) (member : x ∈ Ico (0:ℝ) 1) :=
    ((hasDerivAt_pow 2 x).const_sub 1).sqrt (radicand x member).ne'
  refine ⟨fun x member => (regular x member).differentiableAt.hasDerivAt, ?_⟩
  apply ContinuousOn.congr (f := fun x : ℝ => -(2*x) / (2 * Real.sqrt (1 - x^2)))
  · exact (by fun_prop : Continuous (fun x : ℝ => -(2*x))).continuousOn.div
      (by fun_prop) fun x member => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr
        (radicand x member)).ne'
  intro x member
  change deriv (fun t : ℝ => Real.sqrt (1 - t^2)) x = _
  simpa using! (regular x member).deriv
abbrev TheQuarterCircleHasContinuousDerivativeShortOfOne := p174_l23

theorem p174_l24 {a : ℝ} (inside : a ∈ Ioo (0 : ℝ) 1) :
    IsBounded (deriv semicircle '' Icc 0 a) ∧ hasConstantOn semicircle (Icc 0 a) := by
  have subset : Icc 0 a ⊆ Ico (0:ℝ) 1 := fun _ member => ⟨member.1, member.2.trans_lt inside.2⟩
  have bounded := (isCompact_Icc.image_of_continuousOn (p174_l23.2.mono subset)).isBounded
  have different : (Icc (0:ℝ) a).Nontrivial :=
    ⟨0, left_mem_Icc.mpr inside.1.le, a, right_mem_Icc.mpr inside.1.le, inside.1.ne⟩
  exact ⟨bounded, (theorem_9_5_1 ordConnected_Icc different
    (fun x member => (p174_l23.1 x (subset member)).hasDerivWithinAt)).mpr bounded⟩
abbrev TruncatingTheQuarterCircleBoundsItsSlope := @p174_l24

theorem p174_l24_counterexample :
    IsBounded (deriv semicircle '' Icc (1/4) (1/2)) ∧
      ¬ ∃ a ∈ Ioo (0:ℝ) 1, Icc (1/4:ℝ) (1/2) = Icc 0 a := by
  refine ⟨(p174_l24 (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)).1.subset
    (image_mono (Icc_subset_Icc (by norm_num) le_rfl)), ?_⟩
  rintro ⟨a, inside, same⟩
  have member : (0:ℝ) ∈ Icc (1/4:ℝ) (1/2) := by
    rw [same]; exact left_mem_Icc.mpr inside.1.le
  norm_num at member
abbrev DerivativeBoundednessDoesNotRequireAnInitialInterval := p174_l24_counterexample

theorem example_9_5_2 : ¬ IsBounded (deriv semicircle '' Ico 0 1) ∧
    ¬ hasConstantOn semicircle (Ico 0 1) ∧ UniformContinuousOn semicircle Segment := by
  have unbounded : ¬ IsBounded (deriv semicircle '' Ico 0 1) := by
    intro bounded
    obtain ⟨C, upper⟩ := bounded.exists_norm_le
    have inside : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ico (0:ℝ) 1 :=
      eventually_mem_set.mpr (Ico_mem_nhdsLT zero_lt_one)
    obtain ⟨x, large, member⟩ := ((p145_l19.eventually (eventually_gt_atTop C)).and inside).exists
    have estimate := upper _ (mem_image_of_mem (deriv semicircle) member)
    exact large.not_ge (by simpa only [Real.norm_eq_abs] using estimate)
  have different : (Ico (0:ℝ) 1).Nontrivial :=
    ⟨0, by norm_num, 1/2, by norm_num, by norm_num⟩
  exact ⟨unbounded, mt (theorem_9_5_1 ordConnected_Ico different
    (fun x member => (p174_l23.1 x member).hasDerivWithinAt)).mp unbounded,
    p165_l29 isCompact_Icc (by unfold semicircle; fun_prop)⟩
abbrev TheQuarterCircleIsUniformButNotLipschitzEvenBeforeTheEndpoint := example_9_5_2

theorem example_9_5_3 :
    (∀ x : ℝ, HasDerivAt (fun t => t^2) (2*x) x) ∧
    ¬ UniformContinuous (fun t : ℝ => t^2) ∧
    ∀ I : Set ℝ, OrdConnected I → IsBounded I →
      IsBounded ((fun t => 2*t) '' I) ∧ hasConstantOn (fun t => t^2) I := by
  have derivative (x : ℝ) : HasDerivAt (fun t => t^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  refine ⟨derivative, ?_, fun I interval bounded => ?_⟩
  · have square : (Polynomial.X ^ 2 : Polynomial ℝ).eval = (fun t : ℝ => t^2) := by
      funext x
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [← square]
    exact (example_9_1_3_polynomial (Polynomial.X ^ 2) (by
      rw [Polynomial.degree_X_pow]; norm_num)).2
  obtain ⟨C, positive, estimate⟩ := bounded.exists_pos_norm_le
  have bound (x : ℝ) (member : x ∈ I) : |2*x| ≤ 2*C := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (by simpa using estimate x member) (by norm_num)
  exact ⟨isBounded_iff_forall_norm_le.mpr ⟨2*C, forall_mem_image.mpr fun x member =>
    by simpa only [Real.norm_eq_abs] using bound x member⟩, ⟨_, p174_l12 interval
      (fun x _ => (derivative x).hasDerivWithinAt) (by positivity : 0 < 2*C) bound⟩⟩
abbrev SquaringIsLipschitzOnBoundedIntervalsButNotUniformGlobally := example_9_5_3

end OSearcoid.MetricSpaces.Chapter09
