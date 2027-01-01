import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric MeasureTheory
open scoped Topology Interval
variable {a b z h ε : ℝ} {F D : ℕ → ℝ → ℝ} {g p : ℝ → ℝ}

theorem p303_l23 (regular : ∀ n, ContinuousOn (D n) (Icc a b))
    (uniform : TendstoUniformlyOn D p atTop (Icc a b)) : ContinuousOn p (Icc a b) :=
  uniform.continuousOn (Eventually.of_forall regular).frequently
abbrev UniformDerivativeLimitIsContinuousOnTheClosedInterval := @p303_l23

theorem p303_l26 (continuous : ContinuousOn p (Icc a b)) (center : z ∈ Icc a b)
    (positive : 0 < ε) : ∃ δ > 0, ∀ h : ℝ, |h| < δ → z+h ∈ Icc a b →
      |h * p z - ∫ x in z..z+h, p x| ≤ ε * |h| / 4 := by
  obtain ⟨δ, radius, small⟩ := Metric.continuousWithinAt_iff.mp (continuous z center)
    (ε/4) (by positivity)
  refine ⟨δ, radius, fun h near endpoint => ?_⟩
  have inside := uIcc_subset_Icc center endpoint
  have bound (x : ℝ) (member : x ∈ Ι z (z+h)) : ‖p z - p x‖ ≤ ε/4 := by
    have between := uIoc_subset_uIcc member
    have close : dist x z < δ := by
      rw [Real.dist_eq, abs_lt]
      rw [abs_lt] at near
      rcases mem_uIcc.mp between with ⟨lower, upper⟩ | ⟨lower, upper⟩ <;>
        constructor <;> linarith [near.1, near.2]
    rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    exact (small (inside between) close).le
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const bound
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous.mono inside).intervalIntegrable), intervalIntegral.integral_const,
    smul_eq_mul, add_sub_cancel_left, Real.norm_eq_abs] at estimate
  linarith
abbrev LocalIntegralErrorFromContinuityOfTheLimit := @p303_l26

theorem p303_l31_counterexample (u v : ℝ) : ¬ |u - v| < ε * |(0 : ℝ)| / 4 := by
  simpa using abs_nonneg (u - v)
abbrev StrictApproximationWithZeroIncrementIsImpossible := @p303_l31_counterexample

-- `nonzero` added because of Errata OSearcoid-049.
theorem p303_l33 (pointwise : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (uniform : TendstoUniformlyOn D p atTop (Icc a b)) (center : z ∈ Icc a b)
    (endpoint : z+h ∈ Icc a b) (nonzero : h ≠ 0) (positive : 0 < ε) :
    ∃ n, |F n z - g z| < ε * |h| / 4 ∧ |F n (z+h) - g (z+h)| < ε * |h| / 4 ∧
      sSup ((fun x => D n x - p x) '' Icc a b) < ε/4 ∧
      ∀ x ∈ Icc a b, |D n x - p x| ≤ ε / 8 := by
  have tolerance : 0 < ε * |h| / 4 := by positivity
  obtain ⟨n, first, second, all⟩ := ((Metric.tendsto_nhds.mp (pointwise z center) _ tolerance).and
    ((Metric.tendsto_nhds.mp (pointwise _ endpoint) _ tolerance).and
      (Metric.tendstoUniformlyOn_iff.mp uniform (ε/8) (by positivity)))).exists
  rw [Real.dist_eq] at first second
  have bound (x : ℝ) (member : x ∈ Icc a b) : |D n x - p x| ≤ ε / 8 := by
    rw [abs_sub_comm, ← Real.dist_eq]; exact (all _ member).le
  refine ⟨n, first, second, lt_of_le_of_lt (csSup_le
    ((show (Icc a b).Nonempty from ⟨z, center⟩).image _) ?_) (show ε / 8 < ε / 4 by linarith),
    bound⟩
  rintro _ ⟨x, member, rfl⟩
  exact (le_abs_self _).trans (bound x member)
abbrev OneIndexControlsBothEndpointsAndAllDerivativeErrors := @p303_l33

theorem p303_l34_counterexample :
    sSup ((fun _ : ℝ => (-1 : ℝ)) '' Icc (0:ℝ) 1) < 1/4 ∧
      ¬ |∫ _ in (0:ℝ)..1, (-1 : ℝ)| ≤ 1/4 := by
  have image : ((fun _ : ℝ => (-1 : ℝ)) '' Icc (0:ℝ) 1) = {-1} := by
    ext y
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    intro member
    rw [mem_singleton_iff] at member
    subst y
    exact ⟨0, by norm_num, rfl⟩
  rw [image, csSup_singleton, intervalIntegral.integral_const]
  norm_num
abbrev ASignedUpperBoundAloneCannotControlAbsoluteIntegralError := p303_l34_counterexample

theorem intervalIncrement {f d : ℝ → ℝ} {u v : ℝ}
    (derivative : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (regular : ContinuousOn d (Icc a b)) (left : u ∈ Icc a b) (right : v ∈ Icc a b) :
    (∫ x in u..v, d x) = f v - f u := by
  have inside := uIcc_subset_Icc left right
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
  · exact fun x member => ((derivative x (inside member)).continuousWithinAt).mono inside
  · intro x interior
    exact (((derivative x (inside (Ioo_subset_Icc_self interior))).mono inside).hasDerivAt
      (Icc_mem_nhds interior.1 interior.2)).hasDerivWithinAt
  exact (regular.mono inside).intervalIntegrable

-- The bound is on the absolute value because of Errata OSearcoid-050.
theorem p303_l37 {f d : ℝ → ℝ}
    (derivative : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (regular : ContinuousOn d (Icc a b)) (continuous : ContinuousOn p (Icc a b))
    (center : z ∈ Icc a b) (endpoint : z+h ∈ Icc a b)
    (error : ∀ x ∈ Icc a b, |d x - p x| ≤ ε / 4)
    (flat : |h * p z - ∫ x in z..z+h, p x| ≤ ε * |h| / 4) :
    |f (z+h) - f z - h*p z| ≤ ε * |h| / 2 := by
  have inside := uIcc_subset_Icc center endpoint
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := z) (b := z+h) (f := fun x => d x - p x) (C := ε/4)
    (fun x member => by rw [Real.norm_eq_abs]; exact error x (inside (uIoc_subset_uIcc member)))
  rw [intervalIntegral.integral_sub (regular.mono inside).intervalIntegrable
    (continuous.mono inside).intervalIntegrable, intervalIncrement derivative regular center endpoint,
    add_sub_cancel_left, Real.norm_eq_abs] at estimate
  rw [abs_le] at estimate flat ⊢
  constructor <;> linarith
abbrev UniformDerivativeAndIntegralErrorsBoundTheIncrement := @p303_l37

theorem p303_l53 (f g : ℝ → ℝ) (slope : ℝ)
    (start : |f z - g z| ≤ ε * |h| / 4) (finish : |f (z+h) - g (z+h)| ≤ ε * |h| / 4)
    (change : |f (z+h) - f z - h*slope| ≤ ε * |h| / 2) :
    |g (z+h) - g z - h*slope| ≤ ε * |h| := by
  rw [abs_le] at start finish change ⊢
  constructor <;> linarith
abbrev EndpointApproximationTransfersTheFirstOrderEstimate := @p303_l53

theorem exercise_8_24
    (derivative : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (F n) (D n x) (Icc a b) x)
    (regular : ∀ n, ContinuousOn (D n) (Icc a b))
    (pointwise : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (uniform : TendstoUniformlyOn D p atTop (Icc a b)) :
    DifferentiableOn ℝ g (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt g (p x) (Icc a b) x := by
  suffices result : ∀ x ∈ Icc a b, HasDerivWithinAt g (p x) (Icc a b) x from
    ⟨fun x member => (result x member).differentiableWithinAt, result⟩
  intro x member
  have left : a ∈ Icc a b := left_mem_Icc.mpr (member.1.trans member.2)
  have continuous := p303_l23 regular uniform
  have identity (y : ℝ) (inside : y ∈ Icc a b) :
      g y = (∫ t in a..y, p t) + g a := by
    have inclusion := uIcc_subset_Icc left inside
    have limit : Tendsto (fun n => ∫ t in a..y, D n t) atTop (𝓝 (∫ t in a..y, p t)) :=
      TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (Eventually.of_forall fun n => (regular n).mono inclusion) (uniform.mono inclusion)
    refine sub_eq_iff_eq_add.mp (tendsto_nhds_unique
      ((pointwise y inside).sub (pointwise a left)) ?_)
    exact limit.congr' (Eventually.of_forall fun n =>
      intervalIncrement (derivative n) (regular n) left inside)
  letI : Fact (x ∈ Icc a b) := ⟨member⟩
  have primitive : HasDerivWithinAt (fun y => ∫ t in a..y, p t) (p x) (Icc a b) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (continuous.mono (uIcc_subset_Icc left member)).intervalIntegrable
      (continuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (continuous x member)
  exact (primitive.add_const (g a)).congr_of_mem identity member
abbrev UniformDerivativeLimitsDifferentiateThePointwiseLimit := @exercise_8_24

end OSearcoid.MetricSpaces.Chapter08
