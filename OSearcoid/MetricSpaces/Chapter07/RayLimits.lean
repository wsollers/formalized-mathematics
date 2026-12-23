import OSearcoid.MetricSpaces.Chapter07.Uniform

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Filter Metric Bornology Chapter02 Chapter06
open scoped Topology

def truncated (n : ℕ) (x : Chapter05.Ray) : ℝ :=
  if x.val < reciprocal n then (n : ℝ)+1 else 1 / x.val

theorem p128_l08 (n : ℕ) : BoundedFunction (truncated n) := by
  apply (isBounded_Icc 0 ((n : ℝ)+1)).subset
  rintro _ ⟨x, rfl⟩
  unfold truncated
  split
  · exact ⟨by positivity, le_rfl⟩
  next after =>
    have positive : 0 < x.val := x.property
    refine ⟨by positivity, (div_le_iff₀ positive).mpr ?_⟩
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp (le_of_not_gt after)
abbrev EachTruncatedReciprocalHasAFiniteCeiling := p128_l08

def truncatedFamily (n : ℕ) : BMap Chapter05.Ray ℝ := ⟨truncated n, p128_l08 n⟩

theorem example_7_7_2_pointwise :
    PointwiseLimit truncated (fun x => 1 / x.val) := by
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [example_6_1_7.eventually (gt_mem_nhds x.property)] with n small
  exact (if_neg small.not_gt).symm
abbrev TruncatedReciprocalsEventuallyAgreeAtEachPoint := example_7_7_2_pointwise

theorem example_7_7_2_unbounded : ¬ IsBounded (range truncatedFamily) := by
  intro bound
  have impossible := theorem_7_7_4 (f := truncatedFamily) bound example_7_7_2_pointwise
  obtain ⟨C, upper⟩ := impossible.bddAbove
  obtain ⟨n, large⟩ := exists_nat_gt C
  have estimate := upper (mem_range_self (f := fun x : Chapter05.Ray => 1 / x.val)
    (inversesOnRay n))
  simp [inversesOnRay, reciprocal, one_div] at estimate
  linarith
abbrev TruncatedReciprocalsEscapeEverySupremumBall := example_7_7_2_unbounded

theorem example_7_7_2 : ¬ ∃ g, Tendsto truncatedFamily atTop (𝓝 g) :=
  fun ⟨_, limit⟩ => example_7_7_2_unbounded (theorem_7_6_1_ii limit)
abbrev TruncatedReciprocalsHaveNoBoundedFunctionLimit := example_7_7_2

def inverseScale (r : ℝ) (n : ℕ) (x : Ioi r) := 1 / (((n : ℝ)+1) * x.val)

theorem example_7_7_9_pointwise {r : ℝ} (_lower : 0 ≤ r) :
    PointwiseLimit (inverseScale r) (fun _ => 0) := by
  intro x
  simpa [inverseScale, reciprocal, div_eq_mul_inv, mul_comm, mul_assoc]
    using example_6_1_7.div_const x.val
abbrev InverseScalesVanishAtEachPositivePoint := @example_7_7_9_pointwise

theorem example_7_7_9_unique {r : ℝ} (lower : 0 ≤ r) {g : Ioi r → ℝ}
    (uniform : UniformLimit (inverseScale r) g) : g = fun _ => 0 :=
  uniqueUniform (example_7_7_9_pointwise lower) uniform
abbrev OnlyZeroCanBeAUniformInverseScaleLimit := @example_7_7_9_unique

theorem example_7_7_9_positive {r : ℝ} (positive : 0 < r) :
    (∀ n, BoundedFunction (inverseScale r n)) ∧ UniformLimit (inverseScale r) (fun _ => 0) := by
  have estimate (n : ℕ) (x : Ioi r) : inverseScale r n x ∈ Icc 0 (reciprocal n / r) := by
    have larger : r < x.val := x.property
    have xpos := positive.trans larger
    rw [inverseScale, reciprocal, div_div]
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left larger.le (by positivity))⟩
  refine ⟨fun n => (isBounded_Icc 0 (reciprocal n / r)).subset ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact estimate n x
  apply uniformByBound (error := fun n => reciprocal n / r) (by simpa using example_6_1_7.div_const r)
  intro n x
  simpa [Real.dist_eq, abs_of_nonneg (estimate n x).1] using (estimate n x).2
abbrev PositiveCutoffGivesUniformInverseScaleDecay := @example_7_7_9_positive

theorem example_7_7_9_unbounded (n : ℕ) : ¬ BoundedFunction (inverseScale 0 n) := by
  intro bound
  obtain ⟨C, upper⟩ := bound.bddAbove
  let target := max C 0 + 1
  have positive : 0 < target := by unfold target; positivity
  let x : Ioi (0 : ℝ) := ⟨1 / (((n : ℝ)+1)*target), mem_Ioi.mpr (by positivity)⟩
  have value : inverseScale 0 n x = target := by
    dsimp [inverseScale, x]
    field_simp
  exact (show C < target from (le_max_left _ _).trans_lt (lt_add_one _)).not_ge
    (upper ⟨x, value⟩)
abbrev EveryInverseScaleIsUnboundedNearZero := example_7_7_9_unbounded

theorem example_7_7_9_zero : ¬ ∃ g, UniformLimit (inverseScale 0) g := by
  rintro ⟨g, uniform⟩
  rw [example_7_7_9_unique le_rfl uniform] at uniform
  exact exercise_7_9 example_7_7_9_unbounded
    (by simp [BoundedFunction, definition_7_4_1]) uniform
abbrev NoUniformInverseScaleLimitWithoutCutoff := example_7_7_9_zero

theorem exercise_7_10 : ∃ (F : ℕ → Ioi (0 : ℝ) → ℝ) (g : Ioi (0 : ℝ) → ℝ),
    (∀ n, ¬ BoundedFunction (F n)) ∧ BoundedFunction g ∧ PointwiseLimit F g :=
  ⟨inverseScale 0, fun _ => 0, example_7_7_9_unbounded,
    by simp [BoundedFunction, definition_7_4_1], example_7_7_9_pointwise le_rfl⟩
abbrev UnboundedTermsCanHaveABoundedPointwiseLimit := exercise_7_10

def saturation (n : ℕ) (x : ℝ) := ((n : ℝ)+1)*x / (1 + ((n : ℝ)+1)*x)

theorem exercise_7_14_positive {a : ℝ} (positive : 0 < a) :
    UniformLimit (fun n (x : Ici a) => saturation n x.val) (fun _ => 1) := by
  apply uniformByBound (error := fun n => reciprocal n / a)
    (by simpa using example_6_1_7.div_const a)
  intro n x
  have xpos := positive.trans_le x.property
  have formula : saturation n x.val - 1 = -(1 / (1 + ((n : ℝ)+1)*x.val)) := by
    unfold saturation
    field_simp
    <;> ring
  rw [Real.dist_eq, formula, abs_neg, abs_of_pos (by positivity), reciprocal, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [mul_le_mul_of_nonneg_left x.property (by positivity : 0 ≤ (n : ℝ)+1)]
abbrev SaturationConvergesUniformlyOnClosedPositiveRays := @exercise_7_14_positive

theorem exercise_7_14_zero :
    ¬ ∃ g, UniformLimit (fun n (x : Ici (0 : ℝ)) => saturation n x.val) g := by
  rintro ⟨g, uniform⟩
  obtain ⟨n, small⟩ := (uniform.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).exists
  let x : Ici (0 : ℝ) := ⟨reciprocal n, (reciprocalBounds n).1.le⟩
  have one : g x = 1 := tendsto_nhds_unique (theorem_7_7_8 uniform x)
    (theorem_7_7_8 (exercise_7_14_positive (reciprocalBounds n).1)
      ⟨reciprocal n, mem_Ici.mpr (le_refl (reciprocal n))⟩)
  have value : saturation n x.val = 1/2 := by
    dsimp [x, saturation, reciprocal]
    rw [mul_one_div, div_self (by positivity)]
    norm_num
  have near : dist (saturation n x.val) (g x) < 1/2 := (errorAt uniform n x).trans_lt small
  rw [value, one, Real.dist_eq] at near
  norm_num at near
abbrev SaturationHasNoUniformLimitOnTheNonnegativeRay := exercise_7_14_zero

def constantScale (n : ℕ) (_ : ℝ) := reciprocal n
def scaledLine (n : ℕ) (x : ℝ) := x * constantScale n x

theorem p301_l09 : UniformLimit (fun _ : ℕ => id) (id : ℝ → ℝ) ∧
    UniformLimit constantScale (fun _ => 0) := by
  refine ⟨uniformByBound (error := fun _ => 0) tendsto_const_nhds (by simp),
    uniformByBound example_6_1_7 ?_⟩
  intro n x
  simp [constantScale, Real.dist_eq, abs_of_pos (reciprocalBounds n).1]
abbrev IdentityAndShrinkingConstantsConvergeUniformly := p301_l09

theorem p301_l11 : PointwiseLimit scaledLine (fun _ => 0) ∧
    ∀ n, ¬ BoundedFunction (scaledLine n) := by
  constructor
  · intro x
    simpa [scaledLine, constantScale] using (tendsto_const_nhds (x := x)).mul example_6_1_7
  intro n bound
  obtain ⟨C, ceiling⟩ := bound.bddAbove
  have value : scaledLine n ((C+1)/reciprocal n) = C+1 :=
    div_mul_cancel₀ _ (reciprocalBounds n).1.ne'
  exact (lt_add_one C).not_ge (ceiling ⟨_, value⟩)
abbrev ScaledLinesAreUnboundedYetVanishPointwise := p301_l11

theorem exercise_7_16_product : UniformLimit (fun _ : ℕ => id) (id : ℝ → ℝ) ∧
    UniformLimit constantScale (fun _ => 0) ∧
    ¬ ∃ g, UniformLimit (fun n x => id x * constantScale n x) g := by
  refine ⟨p301_l09.1, p301_l09.2, ?_⟩
  rintro ⟨g, uniform⟩
  rw [uniqueUniform p301_l11.1 uniform] at uniform
  exact exercise_7_9 p301_l11.2 (by simp [BoundedFunction, definition_7_4_1]) uniform
abbrev UniformConvergenceNeedNotSurviveProducts := exercise_7_16_product

theorem exercise_7_16_factor :
    (∀ n x, constantScale n x ∈ Icc (0 : ℝ) 1) ∧ ¬ BoundedFunction (id : ℝ → ℝ) :=
  ⟨fun n _ => Ioc_subset_Icc_self (reciprocalBounds n), fun bound =>
    Chapter01.p026_l54.2.1 (by simpa using bound.bddAbove)⟩
abbrev OneUnboundedFactorSufficesForProductFailure := exercise_7_16_factor

end OSearcoid.MetricSpaces.Chapter07
