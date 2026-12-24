import OSearcoid.MetricSpaces.Chapter12.LocalCompactness
import OSearcoid.MetricSpaces.Chapter11.Components
import OSearcoid.MetricSpaces.Chapter07.Separation
import OSearcoid.MetricSpaces.Chapter02.SetDistance

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter Metric Bornology TopologicalSpace Chapter01 Chapter02 Chapter03 Chapter07
open scoped Topology ENNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem exercise_12_1 {A B : Set X} (apart : Disjoint A B)
    (closed : IsClosed A) (compact : IsCompact B) : 0 < SetDistance A B := by
  obtain ⟨r, positive, separated⟩ := Metric.exists_pos_forall_lt_edist compact closed apart.symm
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr positive) (le_iInf₂ fun a left =>
    le_iInf₂ fun b right => ?_)
  rw [edist_comm]
  exact (separated b right a left).le
abbrev DisjointClosedAndCompactSetsHavePositiveExtendedGap := @exercise_12_1

theorem p306_l06 {sequence : ℕ → X} {z : X} (limit : Tendsto sequence atTop (𝓝 z))
    {family : Set (Set X)} (cover : OpenCover (insert z (range sequence)) family) :
    ∃ U ∈ family, z ∈ U ∧ ∃ k : ℕ, ∀ n ≥ k, sequence n ∈ U := by
  obtain ⟨U, member, inside⟩ := mem_sUnion.mp (cover.2 (mem_insert _ _))
  exact ⟨U, member, inside, eventually_atTop.mp (limit.eventually ((cover.1 U member).mem_nhds inside))⟩
abbrev OneCoverMemberContainsTheLimitAndAnEntireTail := @p306_l06

theorem p306_l09 {sequence : ℕ → X} {z : X} {U : Set X} (contains : z ∈ U)
    {k : ℕ} (tail : ∀ n ≥ k, sequence n ∈ U) {earlier : ℕ → Set X}
    (covers : ∀ n < k, sequence n ∈ earlier n) :
    insert z (range sequence) ⊆ U ∪ ⋃ i ∈ Finset.range k, earlier i := by
  rintro _ (rfl | ⟨n, rfl⟩)
  · exact Or.inl contains
  rcases lt_or_ge n k with before | later
  · exact Or.inr (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr before, covers n before⟩)
  exact Or.inl (tail n later)
abbrev FinitelyManyInitialChoicesCompleteTheTailCover := @p306_l09

theorem exercise_12_2 {sequence : ℕ → X} {z : X} (limit : Tendsto sequence atTop (𝓝 z)) :
    IsCompact ({z} ∪ range sequence) := by
  simpa using limit.isCompact_insert_range
abbrev AConvergentSequenceTogetherWithItsLimitIsCompact := @exercise_12_2

theorem exercise_12_3_i : IsCompact {p : Plane | 2 * p 0 ^ 2 + p 1 ^ 2 = 1} := by
  apply (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  intro p equation
  change 2 * p 0 ^ 2 + p 1 ^ 2 = 1 at equation
  rw [mem_closedBall, dist_comm, example_1_1_8.1]
  simp only [PiLp.zero_apply, sub_zero]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg (p 0)]⟩
abbrev EllipseWithWeightedFirstCoordinateIsCompact := exercise_12_3_i

theorem exercise_12_3_ii : ¬ IsCompact {p : Plane | p 0 * p 1 < 1} := by
  intro compact
  obtain ⟨ceiling, upper⟩ := (compact.image
    (show Continuous (fun p : Plane => p 0) by fun_prop)).bddAbove
  have member : (!₂[ceiling + 1, 0] : Plane) ∈ {p : Plane | p 0 * p 1 < 1} := by
    change (ceiling + 1) * 0 < 1
    simp
  exact (lt_add_one ceiling).not_ge (upper (mem_image_of_mem _ member))
abbrev TheProductSublevelContainsAnUnboundedAxis := exercise_12_3_ii

theorem exercise_12_3_iii : ¬ IsCompact {p : Plane | Real.exp (p 0) = Real.cos (p 1)} := by
  intro compact
  obtain ⟨ceiling, upper⟩ := (compact.image
    (show Continuous (fun p : Plane => p 1) by fun_prop)).bddAbove
  obtain ⟨n, larger⟩ := exists_nat_gt (ceiling / (2 * Real.pi))
  have member : (!₂[0, (n : ℝ) * (2 * Real.pi)] : Plane) ∈
      {p : Plane | Real.exp (p 0) = Real.cos (p 1)} := by
    change Real.exp 0 = Real.cos (n * (2 * Real.pi))
    rw [Real.exp_zero, Real.cos_nat_mul_two_pi]
  exact ((div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp larger).not_ge
    (upper (mem_image_of_mem _ member))
abbrev ExponentialCosineLocusHasUnboundedVerticalProjection := exercise_12_3_iii

theorem exercise_12_3_iv : IsCompact {p : Plane | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1} := by
  apply (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset
  · exact (isClosed_Icc.preimage (show Continuous (fun p : Plane => p 0) by fun_prop)).inter
      (isClosed_Icc.preimage (show Continuous (fun p : Plane => p 1) by fun_prop))
  rintro p ⟨⟨left, right⟩, ⟨bottom, top⟩⟩
  rw [mem_closedBall, dist_comm, example_1_1_8.1]
  simp only [PiLp.zero_apply, sub_zero]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
abbrev ClosedEuclideanUnitSquareIsCompact := exercise_12_3_iv

theorem p306_l13 {f : ℝ → ℝ} (continuous : Continuous f) (a b : ℝ) :
    (f '' Icc a b).OrdConnected ∧ IsCompact (f '' Icc a b) :=
  ⟨(isPreconnected_Icc.image f continuous.continuousOn).ordConnected,
    isCompact_Icc.image continuous⟩
abbrev ContinuousIntervalImageIsOrderConnectedAndCompact := @p306_l13

theorem exercise_12_4 {f : ℝ → ℝ} (continuous : Continuous f) (a b : ℝ) :
    ∃ c d : ℝ, f '' Icc a b = Icc c d := by
  obtain ⟨interval, compact⟩ := p306_l13 continuous a b
  rcases (f '' Icc a b).eq_empty_or_nonempty with empty | inhabited
  · exact ⟨1, 0, empty.trans (Icc_eq_empty_of_lt zero_lt_one).symm⟩
  obtain ⟨c, low, minimum⟩ := compact.exists_isLeast inhabited
  obtain ⟨d, high, maximum⟩ := compact.exists_isGreatest inhabited
  exact ⟨c, d, Subset.antisymm (fun _ member => ⟨minimum member, maximum member⟩)
    (interval.out low high)⟩
abbrev RealContinuousImagesOfClosedBoundedIntervalsAreClosedBoundedIntervals := @exercise_12_4

theorem exercise_12_6 :
    ∃ f : ℚ → ℝ, ¬ Continuous f ∧ ∀ S : Set ℚ, IsCompact S → IsPreconnected S →
      IsCompact (f '' S) ∧ IsPreconnected (f '' S) := by
  let spike (q : ℚ) : ℝ := if q = 0 then 1 else 0
  refine ⟨spike, ?_, fun S _ connected =>
    ⟨(connected.subsingleton.image spike).finite.isCompact,
      (connected.subsingleton.image spike).isPreconnected⟩⟩
  intro continuous
  have opened : IsOpen (spike ⁻¹' Ioi (0 : ℝ)) := isOpen_Ioi.preimage continuous
  have identity : spike ⁻¹' Ioi (0 : ℝ) = {0} := by
    ext q
    by_cases zero : q = 0 <;> simp [spike, zero]
  rw [identity] at opened
  exact Chapter11.p214_l25_singleton 0 opened
abbrev RationalSpikePreservesCompactConnectedSetsWithoutContinuity := exercise_12_6

theorem exercise_12_7 [CompleteSpace Y] {f : X → Y} (copy : Isometry f)
    (dense : DenseRange f) (total : TotallyBounded (univ : Set X)) : CompactSpace Y := by
  have image := total.image copy.uniformContinuous
  rw [image_univ] at image
  exact isCompact_univ_iff.mp (dense.closure_range ▸ image.closure.isCompact_of_isClosed isClosed_closure)
abbrev ACompletionOfATotallyBoundedSpaceIsCompact := @exercise_12_7

theorem exercise_12_8_forward {f : X → Y} (copy : Isometry f)
    (nearest : definition_7_11_2 Y) : boundedToTotal X := by
  intro S bounded
  exact (totallyBounded_image_iff copy.isUniformInducing).mp
    ((theorem_7_11_1_v.mp nearest).2 _ (copy.lipschitz.isBounded_image bounded))
abbrev ProperCompletionForcesTotalBoundednessOnBoundedParts := @exercise_12_8_forward

theorem exercise_12_8_reverse [CompleteSpace Y] {f : X → Y} (copy : Isometry f)
    (dense : DenseRange f) (property : boundedToTotal X) : definition_7_11_2 Y := by
  apply theorem_12_6_1_iii.mpr
  intro y r _
  let U := ball y (r + 1)
  have bounded : IsBounded (f ⁻¹' U) :=
    copy.antilipschitz.isBounded_preimage isBounded_ball
  have image := (property _ bounded).image copy.uniformContinuous
  rw [image_preimage_eq_inter_range] at image
  have denseImage : Dense (range f) := dense
  exact (image.closure.subset ((closedBall_subset_ball (lt_add_one r)).trans
    (denseImage.open_subset_closure_inter isOpen_ball))).isCompact_of_isClosed isClosed_closedBall
abbrev TotalBoundednessOnBoundedPartsMakesEveryCompletionProper := @exercise_12_8_reverse

theorem p306_l15 [CompactSpace X] : TotallyBounded (univ : Set X) := isCompact_univ.totallyBounded
abbrev CompactMetricCarriersAreTotallyBounded := @p306_l15

theorem exercise_12_9 [CompactSpace X] : SeparableSpace X := exercise_7_19 p306_l15
abbrev CompactMetricSpacesAreSeparable := @exercise_12_9

theorem exercise_12_10 {family : Set (Set X)} (countable : family.Countable)
    (compact : ∀ K ∈ family, IsCompact K) (cover : ⋃₀ family = univ) : SeparableSpace X :=
  exercise_7_20 countable cover.ge (fun K member => (compact K member).totallyBounded)
abbrev CountableUnionsOfCompactMetricSubspacesAreSeparable := @exercise_12_10

end OSearcoid.MetricSpaces.Chapter12
