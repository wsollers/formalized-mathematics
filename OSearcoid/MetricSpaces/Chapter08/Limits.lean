import OSearcoid.MetricSpaces.Chapter08.Criteria
import OSearcoid.MetricSpaces.Chapter03.Graphs
import Mathlib.Topology.Algebra.Order.Floor

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric Chapter01 Chapter02 Chapter03
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S : Set X} {z : X} {f : X → Y} {y w : Y}

def definition_8_2_1 (f : X → Y) (S : Set X) (z : X) (y : Y) :=
  z ∈ AccumulationPoints S ∧ Tendsto f (𝓝[S \ {z}] z) (𝓝 y)
abbrev PuncturedLimit {X Y : Type*} [MetricSpace X] [MetricSpace Y] :=
  @definition_8_2_1 X Y _ _

theorem p146_l04 : PuncturedLimit f S z y ↔ z ∈ AccumulationPoints S ∧
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, x ∈ S \ {z} → dist x z < δ → dist (f x) y < ε :=
  and_congr_right fun _ => Metric.tendsto_nhdsWithin_nhds
abbrev FunctionLimitByPuncturedDistanceTest := @p146_l04

theorem limitFilter (accumulates : z ∈ AccumulationPoints S) : (𝓝[S \ {z}] z).NeBot := by
  rwa [accumulation_eq_derivedSet, mem_derivedSet, accPt_principal_iff_nhdsWithin] at accumulates

-- The input is within `δ` of the limit point because of Errata OSearcoid-048.
theorem p302_l16 (first : PuncturedLimit f S z y) (second : PuncturedLimit f S z w)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ x ∈ S \ {z}, dist (f x) y < ε ∧ dist (f x) w < ε ∧ dist w y < 2 * ε := by
  letI := limitFilter first.1
  obtain ⟨x, member, nearY, nearW⟩ := (show ∀ᶠ x in 𝓝[S \ {z}] z,
      x ∈ S \ {z} ∧ dist (f x) y < ε ∧ dist (f x) w < ε from
    Eventually.and self_mem_nhdsWithin ((Metric.tendsto_nhds.mp first.2 ε positive).and
      (Metric.tendsto_nhds.mp second.2 ε positive))).exists
  exact ⟨x, member, nearY, nearW,
    by linarith [dist_triangle w (f x) y, dist_comm w (f x)]⟩
abbrev CommonNearbyDomainPointBoundsTwoCandidateLimits := @p302_l16

theorem p302_l17_counterexample :
    PuncturedLimit (id : ℝ → ℝ) univ 0 0 ∧
      ¬ ∀ x ∈ (univ : Set ℝ) \ {0}, dist (id x) 0 < 1 := by
  refine ⟨⟨?_, tendsto_id.mono_left nhdsWithin_le_nhds⟩, fun all => ?_⟩
  · rw [accumulation_eq_derivedSet, mem_derivedSet, accPt_principal_iff_nhdsWithin,
      ← compl_eq_univ_sdiff]
    infer_instance
  have bad := all 1 (by simp)
  norm_num [Real.dist_eq] at bad
abbrev APointwiseLimitDoesNotControlTheWholePuncturedDomain := p302_l17_counterexample

theorem exercise_8_1 (first : PuncturedLimit f S z y) (second : PuncturedLimit f S z w) :
    y = w := by
  letI := limitFilter first.1
  exact tendsto_nhds_unique first.2 second.2
abbrev PuncturedLimitIsUnique := @exercise_8_1

theorem theorem_8_2_2 (member : z ∈ S) : ContinuousWithinAt f S z ↔
    z ∈ IsolatedPoints S ∨ PuncturedLimit f S z (f z) := by
  by_cases isolated : z ∈ IsolatedPoints S
  · have absent := mt (theorem_2_6_4_ii member).mp (not_not.mpr isolated)
    rw [accumulation_eq_derivedSet, mem_derivedSet] at absent
    exact iff_of_true (continuousWithinAt_of_not_accPt absent) (.inl isolated)
  have accumulation := (theorem_2_6_4_ii member).mpr isolated
  simp only [isolated, false_or, PuncturedLimit, definition_8_2_1, accumulation, true_and]
  exact continuousWithinAt_sdiff_self.symm
abbrev LocalContinuityByIsolationOrPuncturedLimit := @theorem_8_2_2

theorem exercise_8_4 (isolated : z ∈ IsolatedPoints univ) (f : X → Y) : ContinuousAt f z :=
  (continuousWithinAt_univ f z).mp ((theorem_8_2_2 (mem_univ _)).mpr (.inl isolated))
abbrev IsolatedPointsRequireNoFunctionHypotheses := @exercise_8_4

theorem p146_l10 : PuncturedLimit (fun x : ℝ => if x = 1 then 1 / 4 else x ^ 2)
    univ 1 1 := by
  rw [PuncturedLimit, definition_8_2_1, accumulation_eq_derivedSet, mem_derivedSet,
    accPt_principal_iff_nhdsWithin, ← compl_eq_univ_sdiff]
  refine ⟨inferInstance, ?_⟩
  have limit : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 1) (𝓝 1) := by
    have square : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
    simpa using (square.continuousWithinAt (x := 1) (s := {1}ᶜ)).tendsto
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with x (different : x ≠ 1)
  simp [different]
abbrev ChangingTheSquareAtOneLeavesItsPuncturedLimit := p146_l10

def markedAbsolute (x : ℝ) := if x = 0 then 1 else |x|

theorem example_8_2_3_away {x : ℝ} (nonzero : x ≠ 0) :
    ContinuousWithinAt markedAbsolute (Icc (-1) 1) x := by
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_congr (g := fun t : ℝ => |t|) ?_).mpr continuous_id.abs.continuousAt
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds nonzero]
    with t (different : t ≠ 0)
  simp [markedAbsolute, different]
abbrev AlteredAbsoluteValueContinuousOffZero := @example_8_2_3_away

theorem example_8_2_3_limit : PuncturedLimit markedAbsolute (Icc (-1) 1) 0 0 := by
  refine ⟨accumulation_iff.mpr ?_, ?_⟩
  · intro ε positive
    obtain ⟨t, pos, small⟩ := exists_between (lt_min positive zero_lt_one)
    exact ⟨t, ⟨by linarith, (lt_min_iff.mp small).2.le⟩, pos.ne',
      by simpa [Real.dist_eq, abs_of_pos pos] using (lt_min_iff.mp small).1⟩
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  exact fun ε positive => ⟨ε, positive, fun x member near => by
    simpa [markedAbsolute, show x ≠ 0 from member.2, Real.dist_eq] using near⟩
abbrev AlteredAbsoluteValueStillTendsToZero := example_8_2_3_limit

theorem example_8_2_3 : ¬ ContinuousWithinAt markedAbsolute (Icc (-1) 1) 0 := by
  intro continuous
  have equality := exercise_8_1 example_8_2_3_limit
    ⟨example_8_2_3_limit.1, (continuousWithinAt_sdiff_self.mpr continuous).tendsto⟩
  norm_num [markedAbsolute] at equality
abbrev AlteredAbsoluteValueFailsAtTheMarkedPoint := example_8_2_3

def planeRatio (value : ℝ) (p : Plane) :=
  if p = 0 then value else p 0 * p 1 / (p 0 ^ 2 + p 1 ^ 2)

theorem example_8_2_4_away (value : ℝ) {p : Plane} (nonzero : p ≠ 0) :
    ContinuousAt (planeRatio value) p := by
  have denominator : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    intro zero
    apply nonzero
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have smooth : ContinuousAt (fun q : Plane => q 0 * q 1 / (q 0 ^ 2 + q 1 ^ 2)) p :=
    ContinuousAt.div (by fun_prop) (by fun_prop) denominator
  refine (continuousAt_congr ?_).mpr smooth
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show p ∈ ({0} : Set Plane)ᶜ
    from nonzero)] with q (off : q ≠ 0)
  simp [planeRatio, off]
abbrev QuotientOnThePuncturedEuclideanPlaneIsContinuous := @example_8_2_4_away

theorem p146_l42 (value t : ℝ) (nonzero : t ≠ 0) :
    planeRatio value !₂[t,t] = 1 / 2 ∧ planeRatio value !₂[t,2*t] = 2 / 5 := by
  have away (u : ℝ) : (!₂[t,u] : Plane) ≠ 0 :=
    fun equality => nonzero (congrArg (fun p : Plane => p 0) equality)
  simp only [planeRatio, if_neg (away _)]
  change t*t/(t^2+t^2) = 1/2 ∧ t*(2*t)/(t^2+(2*t)^2) = 2/5
  constructor <;> field_simp <;> ring
abbrev TwoDifferentConstantValuesAlongPuncturedRays := p146_l42

theorem example_8_2_4 (value : ℝ) :
    (¬ ∃ y, Tendsto (planeRatio value) (𝓝[≠] 0) (𝓝 y)) ∧
      ¬ ContinuousAt (planeRatio value) 0 := by
  have noLimit : ¬ ∃ y, Tendsto (planeRatio value) (𝓝[≠] 0) (𝓝 y) := by
    rintro ⟨y, limit⟩
    have along (m c : ℝ) (formula : ∀ t : ℝ, t ≠ 0 → planeRatio value !₂[t,m*t] = c) :
        y = c := by
      let ray := fun t : ℝ => (t • (!₂[1,m] : Plane))
      have approaches : Tendsto ray (𝓝[≠] 0) (𝓝[≠] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · have continuous : Continuous ray := continuous_id.smul continuous_const
          simpa [ray] using (continuous.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
        filter_upwards [self_mem_nhdsWithin] with t (nonzero : t ≠ 0)
        intro equality
        have first := congrArg (fun p : Plane => p 0) (show ray t = 0 from equality)
        exact nonzero (by simpa [ray] using first)
      apply tendsto_nhds_unique (limit.comp approaches)
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t (nonzero : t ≠ 0)
      have coordinates : ray t = !₂[t,m*t] := by ext i; fin_cases i <;> simp [ray, mul_comm]
      exact ((congrArg (planeRatio value) coordinates).trans (formula t nonzero)).symm
    have diagonal := along 1 (1/2) fun t ne => by simpa using (p146_l42 value t ne).1
    have doubled := along 2 (2/5) fun t ne => (p146_l42 value t ne).2
    linarith
  exact ⟨noLimit, fun continuous => noLimit ⟨_, continuous.continuousWithinAt.tendsto⟩⟩
abbrev NoValueAtTheOriginRepairsTheTwoRayQuotient := example_8_2_4

theorem exercise_8_2 {x : ℝ} (positive : 0 < x) :
    ¬ ContinuousWithinAt (fun t : ℝ => (⌊t⌋ : ℝ)) (Ioi 0) x ↔ ∃ n : ℤ, x = n := by
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds positive)]
  constructor
  · intro failure
    by_contra notInteger
    have lower := (Int.floor_le x).lt_of_ne (fun equality => notInteger ⟨_, equality.symm⟩)
    exact failure ((continuousOn_floor (α := ℝ) ⌊x⌋).continuousAt
      (mem_of_superset (Ioo_mem_nhds lower (Int.lt_floor_add_one x)) Ioo_subset_Ico_self))
  rintro ⟨n, rfl⟩ continuous
  have impossible := tendsto_nhds_unique
    (continuous.continuousWithinAt (s := Iio (n : ℝ))).tendsto (tendsto_floor_left' (α := ℝ) n)
  change (⌊(n : ℝ)⌋ : ℝ) = (n : ℝ) - 1 at impossible
  rw [Int.floor_intCast] at impossible
  linarith
abbrev FloorJumpsExactlyAtPositiveIntegers := @exercise_8_2

end OSearcoid.MetricSpaces.Chapter08
