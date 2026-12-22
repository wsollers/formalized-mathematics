import OSearcoid.MetricSpaces.Chapter08.Criteria
import OSearcoid.MetricSpaces.Chapter01.PointFunctions
import OSearcoid.MetricSpaces.Chapter04.Density

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Metric Filter Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {A B : Set X}

def exceptionalPointTopology : TopologicalSpace ℝ where
  IsOpen U := 0 ∈ U → Uᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter U V first second member := by
    rw [compl_inter]
    exact (first member.1).union (second member.2)
  isOpen_sUnion family opens member := by
    obtain ⟨U, inside, zero⟩ := member
    exact (opens U inside zero).mono (compl_subset_compl.mpr (subset_sUnion_of_mem inside))

theorem p147_l10 :
    let original : TopologicalSpace ℝ := inferInstance
    letI := exceptionalPointTopology
    (∀ x : ℝ, ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝 x) → ∀ᶠ n in atTop, a n = x) ∧
      ¬ @Continuous ℝ ℝ exceptionalPointTopology original id := by
  let original : TopologicalSpace ℝ := inferInstance
  have usual : @IsOpen ℝ original (Iio 1) := isOpen_Iio
  have many : ¬ (Ici (1:ℝ)).Countable := by
    intro countable
    have empty := exercise_3_12_interior countable
    rw [interior_Ici] at empty
    exact (nonempty_Ioi : (Ioi (1 : ℝ)).Nonempty).ne_empty empty
  letI := exceptionalPointTopology
  constructor
  · intro x a limit
    let U := (range a \ {x})ᶜ
    have opened : IsOpen U := by
      change 0 ∈ U → Uᶜ.Countable
      intro _
      rw [show Uᶜ = range a \ {x} by simp [U]]
      exact (countable_range a).mono sdiff_subset
    filter_upwards [limit.eventually (opened.mem_nhds (show x ∈ U by simp [U]))] with n member
    by_contra distinct
    exact member ⟨mem_range_self _, distinct⟩
  intro continuous
  have opened : IsOpen (Iio (1:ℝ)) := continuous_def.mp continuous _ usual
  change (0:ℝ) ∈ Iio 1 → (Iio (1:ℝ))ᶜ.Countable at opened
  exact many (by simpa using opened (mem_Iio.mpr zero_lt_one))
abbrev SequenceTestsCanMissDiscontinuityOutsideMetricSpaces := p147_l10

theorem question_8_3_8 (z : X) : Continuous (PointFunction z) :=
  continuous_const.dist continuous_id
abbrev DistanceFromAFixedPointIsContinuous := @question_8_3_8

theorem p150_l06 (z : X) (a b : ℝ) :
    PointFunction z ⁻¹' Ioo a b = ball z b ∩ (closedBall z a)ᶜ ∧
    IsOpen (PointFunction z ⁻¹' Ioo a b) := by
  refine ⟨?_, isOpen_Ioo.preimage (question_8_3_8 _)⟩
  ext x
  simp [PointFunction, definition_1_2_1, mem_ball, mem_closedBall, dist_comm z x, and_comm]
abbrev AnnulusIsAnOpenIntervalPreimage := @p150_l06

theorem p150_l25 (E : Type*) [NormedAddCommGroup E] : Continuous (fun x : E => ‖x‖) :=
  continuous_norm
abbrev NormContinuousForItsOwnMetric := @p150_l25

theorem theorem_8_3_11 {f : X → Y} (continuous : Continuous f)
    {copy : range f → Z} (preserves : Isometry copy) :
    Continuous (fun x => copy ⟨f x, mem_range_self x⟩) :=
  preserves.continuous.comp (continuous.subtype_mk _)
abbrev ReembeddingOnlyTheRangePreservesContinuity := @theorem_8_3_11

theorem exercise_8_6 (closed : IsClosed A) : Continuous (fun x => PointDistance x A) :=
  Metric.continuous_infEDist
abbrev ExtendedDistanceToAClosedSetIsContinuous := @exercise_8_6

theorem exercise_8_6_real (inhabited : A.Nonempty) (closed : IsClosed A) :
    Continuous (fun x => infDist x A) := continuous_infDist_pt A
abbrev RealDistanceToANonemptyClosedSetIsContinuous := @exercise_8_6_real

def separator (A B : Set X) (x : X) := infDist x B / (infDist x A + infDist x B)

section Separate
variable (left : IsClosed A) (right : IsClosed B) (hasA : A.Nonempty) (hasB : B.Nonempty)
  (apart : Disjoint A B)
include left right hasA hasB apart

theorem p152_l09 (x : X) : 0 < infDist x A + infDist x B := by
  by_cases member : x ∈ A
  · exact add_pos_of_nonneg_of_pos infDist_nonneg
      ((right.notMem_iff_infDist_pos hasB).mp (disjoint_left.mp apart member))
  exact add_pos_of_pos_of_nonneg ((left.notMem_iff_infDist_pos hasA).mp member) infDist_nonneg

theorem example_8_3_12 : Continuous (separator A B) :=
  (continuous_infDist_pt B).div ((continuous_infDist_pt A).add (continuous_infDist_pt B))
    fun x => (p152_l09 left right hasA hasB apart x).ne'

theorem p152_l20 (x : X) : (x ∈ A → separator A B x = 1) ∧
    (x ∈ B → separator A B x = 0) ∧ (x ∉ A → x ∉ B → separator A B x ∈ Ioo 0 1) := by
  have positive := p152_l09 left right hasA hasB apart x
  unfold separator
  refine ⟨fun member => ?_, fun member => by rw [infDist_zero_of_mem member, zero_div],
    fun outsideA outsideB => ?_⟩
  · rw [div_eq_iff positive.ne', infDist_zero_of_mem member, zero_add, one_mul]
  exact ⟨div_pos ((right.notMem_iff_infDist_pos hasB).mp outsideB) positive,
    (div_lt_one positive).mpr (lt_add_of_pos_left _
      ((left.notMem_iff_infDist_pos hasA).mp outsideA))⟩

theorem p152_l22 :
    let U := separator A B ⁻¹' Ioc (1/2) 1
    let V := separator A B ⁻¹' Ico 0 (1/2)
    IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V := by
  have values := p152_l20 left right hasA hasB apart
  have continuous := example_8_3_12 left right hasA hasB apart
  have bound (x : X) : separator A B x ∈ Icc 0 1 := by
    by_cases inA : x ∈ A
    · simp [(values x).1 inA]
    by_cases inB : x ∈ B
    · simp [(values x).2.1 inB]
    exact Ioo_subset_Icc_self ((values x).2.2 inA inB)
  have upper : separator A B ⁻¹' Ioc (1/2) 1 = separator A B ⁻¹' Ioi (1/2) :=
    Set.ext fun x => and_iff_left (bound x).2
  have lower : separator A B ⁻¹' Ico 0 (1/2) = separator A B ⁻¹' Iio (1/2) :=
    Set.ext fun x => and_iff_right (bound x).1
  dsimp only
  rw [upper, lower]
  exact ⟨isOpen_Ioi.preimage continuous, isOpen_Iio.preimage continuous,
    disjoint_left.mpr fun x above below => lt_asymm
      (show 1/2 < separator A B x from above) (show separator A B x < 1/2 from below),
    fun x inside => by norm_num [(values x).1 inside],
    fun x inside => by norm_num [(values x).2.1 inside]⟩

end Separate
abbrev TwoDistancesHaveStrictlyPositiveSum := @p152_l09
abbrev DistanceQuotientContinuouslySeparatesClosedSets := @example_8_3_12
abbrev SeparatorValuesOnBothSetsAndTheirExterior := @p152_l20
abbrev HalfLevelTracesGiveDisjointOpenNeighborhoods := @p152_l22

open Classical in
def rationalMark (x : ℝ) : ℝ := if x ∈ rationalLine then 1 else 0

theorem p302_l20 : EqOn rationalMark (fun _ => 1) rationalLine ∧
    EqOn rationalMark (fun _ => 0) rationalLineᶜ :=
  ⟨fun _ member => if_pos member, fun _ member => if_neg member⟩
abbrev RationalIndicatorHasTwoConstantRestrictions := p302_l20

theorem p302_l22 (x : ℝ) : ¬ ContinuousAt rationalMark x := by
  intro localLimit
  obtain ⟨δ, positive, close⟩ := Metric.continuousAt_iff.mp localLimit (1/2) (by norm_num)
  have meets {S : Set ℝ} (dense : Dense S) := dense_iff_inter_open.mp dense
    (ball x δ) isOpen_ball ⟨x, mem_ball_self positive⟩
  obtain ⟨a, nearA, memberA⟩ := meets (example_4_2_3 ℝ).2.1
  obtain ⟨b, nearB, memberB⟩ := meets (example_4_2_3 ℝ).2.2
  have incompatible := (dist_triangle_right (rationalMark a) (rationalMark b)
    (rationalMark x)).trans_lt (add_lt_add (close nearA) (close nearB))
  rw [p302_l20.1 memberA, p302_l20.2 memberB] at incompatible
  norm_num [Real.dist_eq] at incompatible
abbrev RationalIndicatorFailsContinuityAtEveryReal := p302_l22

theorem exercise_8_3 : ∃ g : ℝ → ℝ, ∃ S : Set ℝ,
    (∀ x, ¬ ContinuousAt g x) ∧ ContinuousOn g S ∧ ContinuousOn g Sᶜ :=
  ⟨rationalMark, rationalLine, p302_l22, continuousOn_const.congr p302_l20.1,
    continuousOn_const.congr p302_l20.2⟩
abbrev TwoContinuousRestrictionsOfANowhereContinuousFunction := exercise_8_3

theorem exercise_8_10_forward {f : X → Y} (nonempty : A.Nonempty)
    (localLimits : ∀ x ∈ A, ContinuousAt f x) : Continuous (A.restrict f) :=
  continuousOn_iff_continuous_restrict.mp fun x inside =>
    (localLimits x inside).continuousWithinAt
abbrev AmbientContinuityImpliesContinuousRestriction := @exercise_8_10_forward

theorem exercise_8_10_converse : ∃ g : ℝ → ℝ, ∃ S : Set ℝ, S.Nonempty ∧
    Continuous (S.restrict g) ∧ ¬ ∀ x ∈ S, ContinuousAt g x :=
  ⟨rationalMark, rationalLine, ⟨_, mem_range_self (0:ℚ)⟩,
    continuousOn_iff_continuous_restrict.mp (continuousOn_const.congr p302_l20.1),
    fun localLimits => p302_l22 _ (localLimits _ (mem_range_self (0:ℚ)))⟩
abbrev RestrictionDoesNotTestAmbientContinuity := exercise_8_10_converse

end OSearcoid.MetricSpaces.Chapter08
