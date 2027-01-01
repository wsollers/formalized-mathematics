import OSearcoid.MetricSpaces.Chapter06.Truncation

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Filter MeasureTheory Chapter01 Chapter02
open scoped Topology Interval

abbrev Curves := C(Segment, ℝ)
def traceOf (g : Curves) (t : ℝ) := g (clamp t)
def errorOn (g : Curves) (a : ℝ) := ∫ t in a..1, |traceOf g t - singular t|

theorem traceContinuous (g : Curves) : Continuous (traceOf g) :=
  g.continuous.comp clampContinuous

theorem traceApproximation (n : ℕ) {t : ℝ} (inside : t ∈ Icc (0 : ℝ) 1) :
    traceOf (approximation n) t = TruncatedProfile n t := by
  rw [traceOf, clamp, projIcc_of_mem zero_le_one inside]
  rfl

theorem p113_l16 {p n : ℕ} (later : p ≤ n) {t : ℝ} (inside : t ∈ Icc (cutoff p) 1) :
    traceOf (approximation n) t = singular t :=
  (traceApproximation _ ⟨(cutBounds p).1.le.trans inside.1, inside.2⟩).trans
    (rightProfile n ((cutAntitone later).trans inside.1))
abbrev TruncationsStabilizeAwayFromTheOrigin := @p113_l16

private theorem errorBound (g : Curves) {a : ℝ} (inside : a ∈ Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (integrable : IntervalIntegrable f volume 0 1)
    (agrees : EqOn f singular (Icc a 1)) :
    0 ≤ errorOn g a ∧ errorOn g a ≤ ∫ t in (0 : ℝ)..1, |traceOf g t - f t| := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall inside.2 (fun _ => abs_nonneg _), ?_⟩
  have gap := (((traceContinuous g).intervalIntegrable 0 1 (μ := volume)).sub integrable).abs
  calc
    errorOn g a = ∫ t in a..1, |traceOf g t - f t| :=
      intervalIntegral.integral_congr_Ioo_of_le inside.2 fun t member => by
        rw [agrees (Ioo_subset_Icc_self member)]
    _ ≤ _ := intervalIntegral.integral_mono_interval inside.1.le inside.2 le_rfl
      (Eventually.of_forall fun _ => abs_nonneg _) gap

theorem p113_l23 (g : Curves) {p n : ℕ} (later : p ≤ n) :
    0 ≤ errorOn g (cutoff p) ∧ errorOn g (cutoff p) ≤ areaGap g (approximation n) :=
  errorBound g (cutBounds p) ((traceContinuous (approximation n)).intervalIntegrable 0 1)
    (fun _ inside => p113_l16 later inside)
abbrev FixedInteriorErrorBoundsTheFullAreaGapFromBelow := @p113_l23

theorem p113_l33 {g : Curves} (limit : convergesFor exercise_1_13_a.toSpace approximation g)
    (p : ℕ) : errorOn g (cutoff p) = 0 := by
  have vanishes : Tendsto (fun n => areaGap g (approximation n)) atTop (𝓝 0) := by
    letI := exercise_1_13_a.toSpace
    have distance := (theorem_6_1_4 (x := approximation) (z := g)).mp limit
    exact distance.congr' (Eventually.of_forall fun n => exercise_1_13_a.symm (approximation n) g)
  exact le_antisymm (ge_of_tendsto vanishes ((eventually_ge_atTop p).mono
    fun _ later => (p113_l23 g later).2)) (p113_l23 g (le_refl p)).1
abbrev HypotheticalLimitForcesAllInteriorAreaErrorsToVanish := @p113_l33

theorem p113_l40_counterexample :
    errorOn (0 : Curves) (cutoff 0) = 0 ∧ traceOf (0 : Curves) 1 ≠ singular 1 := by
  norm_num [errorOn, cutoff, height, traceOf, singular]
abbrev DegenerateEndpointIntegralDoesNotDetermineValue := p113_l40_counterexample

-- `proper : a < 1` added because of Errata OSearcoid-015.
theorem p113_l40_proper {g : Curves} {a : ℝ} (positive : 0 < a) (proper : a < 1)
    (zero : errorOn g a = 0) : EqOn (traceOf g) singular (Icc a 1) := by
  have regular : ContinuousOn singular (Icc a 1) :=
    continuousOn_id.sqrt.inv₀ fun _ member => (Real.sqrt_pos.mpr (positive.trans_le member.1)).ne'
  intro t inside
  by_contra different
  have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0 : ℝ)) proper continuousOn_const
    (((traceContinuous g).continuousOn.sub regular).abs) (fun _ _ => abs_nonneg _)
    ⟨t, inside, abs_pos.mpr (sub_ne_zero.mpr different)⟩
  rw [intervalIntegral.integral_zero] at strict
  exact strict.ne zero.symm
abbrev PositiveLengthZeroAreaForcesPointwiseAgreement := @p113_l40_proper

theorem p113_l47 (g : Curves) (vanishes : ∀ p, errorOn g (cutoff p) = 0) :
    EqOn (traceOf g) singular (Ioc 0 1) := by
  intro t inside
  have tends : Tendsto cutoff atTop (𝓝 0) := by
    change Tendsto (fun n => 1 / height n ^ 2) atTop (𝓝 0)
    simpa [height, reciprocal, div_pow] using example_6_1_7.pow 2
  obtain ⟨n, small⟩ := (tends.eventually (gt_mem_nhds inside.1)).exists
  exact p113_l40_proper (cutBounds n).1 (small.trans_le inside.2) (vanishes n)
    ⟨small.le, inside.2⟩
abbrev AllInteriorErrorsTogetherDetermineThePositiveBranch := p113_l47

theorem p113_l50 : Tendsto singular (𝓝[>] 0) atTop := by
  apply (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/2 : ℝ) < 0)).congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t positive
  exact singularPower (le_of_lt positive)
abbrev InverseSquareRootBlowsUpFromTheRight := p113_l50

private theorem mismatch {f : ℝ → ℝ} (continuous : ContinuousAt f 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f t ≠ singular t := by
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0+1 :=
    (continuous.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (lt_add_one _))
  have large := p113_l50.eventually (eventually_gt_atTop (f 0+1))
  have positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have below : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t, inside, first, second⟩ := ((positive.and below).and (small.and large)).exists
  exact ⟨t, inside, (first.trans second).ne⟩

theorem example_6_8_6 : ¬ ∃ g, convergesFor exercise_1_13_a.toSpace approximation g := by
  rintro ⟨g, limit⟩
  obtain ⟨_, inside, different⟩ := mismatch (traceContinuous g).continuousAt
  exact different (p113_l47 g (p113_l33 limit) ⟨inside.1, inside.2.le⟩)
abbrev AreaCauchyTruncationsHaveNoContinuousLimit := example_6_8_6

def p116_l25 (endpoint t : ℝ) : ℝ := if t = 0 then endpoint else singular t
abbrev AssignedEndpointSingularity := p116_l25

theorem p116_l28 (endpoint : ℝ) :
    AssignedEndpointSingularity endpoint 0 = endpoint ∧
    ¬ ContinuousWithinAt (AssignedEndpointSingularity endpoint) (Icc 0 1) 0 ∧
    IntervalIntegrable (AssignedEndpointSingularity endpoint) volume 0 1 := by
  refine ⟨if_pos rfl, ?_, ?_⟩
  · intro continuous
    have inside : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem (mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self)
        (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
    have right := continuous.mono_of_mem_nhdsWithin inside
    have small := right.tendsto.eventually (gt_mem_nhds (lt_add_one _))
    have large := p113_l50.eventually
      (eventually_gt_atTop (AssignedEndpointSingularity endpoint 0 + 1))
    have positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, pos, low, high⟩ := (positive.and (small.and large)).exists
    exact ((low.trans high).ne (if_neg pos.ne'))
  apply (singularIntegrable le_rfl zero_le_one).congr_uIoo
  rw [uIoo_of_le zero_le_one]
  exact fun _ inside => (if_neg inside.1.ne').symm
abbrev EveryEndpointAssignmentIsIntegrableButDiscontinuous := p116_l28

def evaluateCurve (endpoint : ℝ) : Option Curves → ℝ → ℝ
  | none => AssignedEndpointSingularity endpoint
  | some g => traceOf g

def extendedArea (endpoint : ℝ) (f g : Option Curves) :=
  ∫ t in (0 : ℝ)..1, |evaluateCurve endpoint f t - evaluateCurve endpoint g t|

private theorem gapPositive (endpoint : ℝ) (g : Curves) :
    0 < extendedArea endpoint (some g) none := by
  obtain ⟨t, inside, different⟩ := mismatch (traceContinuous g).continuousAt
  have lower := errorBound g ⟨inside.1, inside.2.le⟩ (p116_l28 endpoint).2.2
    (fun u member => if_neg (inside.1.trans_le member.1).ne')
  have nonzero : errorOn g t ≠ 0 := fun zero =>
    different (p113_l40_proper inside.1 inside.2 zero ⟨le_rfl, inside.2.le⟩)
  exact (lt_of_le_of_ne lower.1 nonzero.symm).trans_le lower.2

theorem example_6_11_2_metric (endpoint : ℝ) : IsMetric (extendedArea endpoint) ∧
    ∀ f g, extendedArea endpoint (some f) (some g) = areaGap f g := by
  have integrable (f) : IntervalIntegrable (evaluateCurve endpoint f) volume 0 1 := by
    cases f with
    | none => exact (p116_l28 endpoint).2.2
    | some g => exact (traceContinuous g).intervalIntegrable _ _
  have symmetry (f g) : extendedArea endpoint f g = extendedArea endpoint g f :=
    intervalIntegral.integral_congr fun _ _ => abs_sub_comm _ _
  refine ⟨⟨fun _ _ => intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => abs_nonneg _),
    ?_, symmetry, ?_⟩, fun _ _ => rfl⟩
  · intro f g
    cases f <;> cases g
    · simp [extendedArea]
    · rename_i g
      rw [symmetry]
      exact iff_of_false (gapPositive endpoint g).ne' (by simp)
    · rename_i f
      exact iff_of_false (gapPositive endpoint f).ne' (by simp)
    · rename_i f g
      exact (exercise_1_13_a.zero f g).trans ⟨congrArg some, Option.some.inj⟩
  intro f g h
  unfold extendedArea
  have gap (a b) := ((integrable a).sub (integrable b)).abs
  rw [← intervalIntegral.integral_add (gap f g) (gap g h)]
  exact intervalIntegral.integral_mono_on zero_le_one (gap f h) ((gap f g).add (gap g h))
    fun t _ => abs_sub_le _ (evaluateCurve endpoint g t) _
abbrev IntegralFormulaExtendsToOneChosenSingularity := example_6_11_2_metric

theorem p116_l34 (endpoint : ℝ) (n : ℕ) :
    extendedArea endpoint (some (approximation n)) none = 3/(2*height n) := by
  have same : EqOn (fun t => |evaluateCurve endpoint (some (approximation n)) t -
      evaluateCurve endpoint none t|) (fun t => singular t - TruncatedProfile n t) (Ioo 0 1) := by
    intro t inside
    change |traceOf (approximation n) t - AssignedEndpointSingularity endpoint t| = _
    rw [traceApproximation n (Ioo_subset_Icc_self inside), AssignedEndpointSingularity,
      p116_l25, if_neg inside.1.ne', abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (belowSingularity n inside.1))]
  rw [extendedArea, intervalIntegral.integral_congr_Ioo_of_le zero_le_one same,
    intervalIntegral.integral_sub (singularIntegrable le_rfl zero_le_one)
      ((example_6_8_6_continuous n).intervalIntegrable _ _),
    singularArea le_rfl zero_le_one, Real.sqrt_zero, truncationArea]
  ring
abbrev ExactDistanceFromTruncationToAddedFunction := p116_l34

theorem example_6_11_2 (endpoint : ℝ) :
    convergesFor (example_6_11_2_metric endpoint).1.toSpace (some ∘ approximation) none := by
  have limit : Tendsto (fun n => extendedArea endpoint (some (approximation n)) none)
      atTop (𝓝 0) := by
    simp_rw [p116_l34]
    have scaled := example_6_1_7.const_mul (3/2)
    rw [mul_zero] at scaled
    exact scaled.congr' (Eventually.of_forall fun n => by
      have positive : 0 < (n : ℝ) + 1 := by positivity
      unfold reciprocal height
      field_simp <;> ring)
  letI := (example_6_11_2_metric endpoint).1.toSpace
  exact theorem_6_1_4.mpr limit
abbrev TruncationsConvergeInEachOneFunctionExtension := example_6_11_2

theorem question_6_11_2 {a b : ℝ} (different : a ≠ b) :
    ¬ EqOn (AssignedEndpointSingularity a) (AssignedEndpointSingularity b) (Icc 0 1) ∧
    (∫ t in (0 : ℝ)..1, |AssignedEndpointSingularity a t - AssignedEndpointSingularity b t|) = 0 := by
  constructor
  · intro equal
    have atZero := equal (left_mem_Icc.mpr zero_le_one)
    apply different
    simpa [AssignedEndpointSingularity, p116_l25] using atZero
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun _ => (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  exact fun t inside => by simp [AssignedEndpointSingularity, p116_l25, inside.1.ne']
abbrev TwoEndpointChoicesTogetherWouldDestroySeparation := @question_6_11_2

end OSearcoid.MetricSpaces.Chapter06
