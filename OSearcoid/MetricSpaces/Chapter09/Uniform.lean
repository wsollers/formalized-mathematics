import OSearcoid.MetricSpaces.Chapter07.ProperProducts
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Bornology Metric Chapter01 Chapter07
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S : Set X} {f : X → Y}

theorem definition_9_1_1 : UniformContinuousOn f S ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ z ∈ S, dist x z < δ → dist (f x) (f z) < ε :=
  Metric.uniformContinuousOn_iff
abbrev OneRadiusForAllPairsInTheSet := @definition_9_1_1

theorem theorem_9_1_2_i (uniform : UniformContinuousOn f S) : Continuous (S.restrict f) :=
  (uniformContinuousOn_iff_restrict.mp uniform).continuous
abbrev UniformContinuityGivesContinuousRestriction := @theorem_9_1_2_i

theorem theorem_9_1_2_ii (uniform : UniformContinuous f) (S : Set X) :
    UniformContinuous (S.restrict f) :=
  uniformContinuousOn_iff_restrict.mp uniform.uniformContinuousOn
abbrev UniformContinuityPassesToRestrictions := @theorem_9_1_2_ii

theorem definition_9_1_4 (X : Type*) [MetricSpace X] :
    CompactSpace X ↔ IsBounded (univ : Set X) ∧ definition_7_11_2 X := by
  constructor
  · intro compact
    exact ⟨isCompact_univ.isBounded, theorem_7_11_1_i.mpr inferInstance⟩
  rintro ⟨bounded, nearest⟩
  letI := theorem_7_11_1_i.mp nearest
  exact compactSpace_iff_isBounded_univ.mpr bounded
abbrev CompactnessByBoundednessAndUniversalNearestPoints := definition_9_1_4

theorem p165_l29 (compact : IsCompact S) (continuous : ContinuousOn f S) :
    UniformContinuousOn f S :=
  compact.uniformContinuousOn_of_continuous continuous
abbrev ContinuousOnCompactSetsIsUniform := @p165_l29

-- `f` is continuous on the whole space because of Errata OSearcoid-027.
theorem theorem_9_1_5 (nearest : definition_7_11_2 X) (continuous : Continuous f)
    (bounded : IsBounded S) : UniformContinuousOn f S := by
  letI := theorem_7_11_1_i.mp nearest
  exact (p165_l29 bounded.isCompact_closure continuous.continuousOn).mono subset_closure
abbrev GlobalContinuityInProperSpacesIsUniformOnBoundedParts := @theorem_9_1_5

theorem p166_l07 (nearest : definition_7_11_2 X) (continuous : Continuous f)
    (bounded : IsBounded S) {ε : ℝ} (positive : 0 < ε) :
    ∃ n : ℕ, ∀ x ∈ S, f '' ball x (1 / ((n : ℝ) + 1)) ⊆ ball (f x) ε := by
  letI := theorem_7_11_1_i.mp nearest
  obtain ⟨δ, radius, controls⟩ := Metric.mem_uniformity_dist.mp
    (bounded.isCompact_closure.uniformContinuousAt_of_continuousAt f
      (fun _ _ => continuous.continuousAt) (dist_mem_uniformity positive))
  obtain ⟨n, small⟩ := (Chapter06.example_6_1_7.eventually (gt_mem_nhds radius)).exists
  refine ⟨n, fun x inside => ?_⟩
  rintro _ ⟨y, near, rfl⟩
  rw [mem_ball, dist_comm]
  exact controls ((dist_comm x y).trans_lt ((mem_ball.mp near).trans small))
    (subset_closure inside)
abbrev AReciprocalRadiusControlsEvenExternalNeighbors := @p166_l07

-- Specialize only after fixing the metric, so the default Pi topology cannot take precedence.
def closedBoundedConclusions {T : Type*} (space : MetricSpace T) (Y : Type*) [MetricSpace Y] : Prop :=
  letI := space
  ∀ S : Set T, IsClosed S → IsBounded S → definition_7_11_2 S ∧
    ∀ g : S → Y, Continuous g → UniformContinuous g

private theorem uniformOnClosedBounded {T : Type*} {space : MetricSpace T}
    (productProperties : productConclusions space) : closedBoundedConclusions space Y := by
  letI := space
  dsimp only [closedBoundedConclusions]
  intro S closed bounded
  have nearest := (productProperties.2.2 S closed).1
  letI : ProperSpace T := theorem_7_11_1_i.mp productProperties.1
  letI := isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded closed bounded)
  exact ⟨nearest, fun _ => CompactSpace.uniformContinuous_of_continuous⟩

theorem example_9_1_7 {n : ℕ} [NeZero n] {d : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n => ℝ) d) :
    closedBoundedConclusions conserving.1.toSpace Y :=
  uniformOnClosedBounded (example_7_13_2_real conserving)
abbrev ClosedBoundedConservingRealTuplesSupportUniformContinuity := @example_9_1_7

theorem example_9_1_10 (T : Type*) (g : T → Y) :
    letI := (example_1_1_7 T).toSpace
    UniformContinuous g := by
  classical
  letI := (example_1_1_7 T).toSpace
  refine Metric.uniformContinuous_iff.mpr fun ε positive => ⟨1, zero_lt_one, ?_⟩
  intro x y near
  change Chapter01.discrete x y < 1 at near
  by_cases equal : x = y
  · simpa [equal] using positive
  simp [Chapter01.discrete, equal] at near
abbrev EveryMapOutOfTheUnitDiscreteMetricIsUniform := @example_9_1_10

theorem p167_l17 (T : Type*) [Infinite T] :
    letI := (example_1_1_7 T).toSpace
    ¬ definition_7_11_2 T := (example_7_11_4_discrete T).2.2
abbrev AnInfiniteUnitDiscreteSpaceIsNotProper := @p167_l17

theorem theorem_9_2_1_i (uniform : UniformContinuous f) {sequence : ℕ → X}
    (cauchy : CauchySeq sequence) : CauchySeq (f ∘ sequence) :=
  uniform.comp_cauchySeq cauchy
abbrev UniformMapsPreserveCauchySequences := @theorem_9_2_1_i

theorem theorem_9_2_1_ii (uniform : UniformContinuous f) (total : TotallyBounded S) :
    TotallyBounded (f '' S) := total.image uniform
abbrev UniformMapsPreserveTotalBoundedness := @theorem_9_2_1_ii

-- The image is that of the compact subset because of Errata OSearcoid-022.
theorem theorem_9_2_1_iii (uniform : UniformContinuous f) (compact : IsCompact S) :
    IsCompact (f '' S) := compact.image uniform.continuous
abbrev UniformMapsPreserveCompactSets := @theorem_9_2_1_iii

theorem totalImage (uniform : UniformContinuousOn f S) (total : TotallyBounded S) :
    TotallyBounded (f '' S) := by
  have internal : TotallyBounded (univ : Set S) := by
    rw [← totallyBounded_image_iff isometry_subtype_coe.isUniformInducing]
    simpa using total
  simpa only [image_univ, Set.range_restrict] using
    internal.image (uniformContinuousOn_iff_restrict.mp uniform)

-- `≤` instead of `<` because of Errata OSearcoid-021.
theorem p168_l18_bound {ε : ℝ} (positive : 0 < ε)
    (pairs : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < ε) : diam (f '' S) ≤ ε :=
  diam_le_of_forall_dist_le positive.le (forall_mem_image.mpr fun x first =>
    forall_mem_image.mpr fun y second => (pairs x first y second).le)
abbrev StrictPairwiseBoundsGiveANonstrictDiameterBound := @p168_l18_bound

theorem p168_l18_counterexample :
    ∃ x : Ioo (0 : ℝ) 1, (∀ a b : Ioo (0 : ℝ) 1, dist a.val b.val < 1) ∧
      diam (Subtype.val '' ball x 2) = 1 := by
  have pairs (a b : Ioo (0:ℝ) 1) : dist a.val b.val < 1 := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [a.property.1, a.property.2, b.property.1, b.property.2]
  let x : Ioo (0:ℝ) 1 := ⟨1/2, by norm_num⟩
  have whole : ball x 2 = univ := eq_univ_of_forall fun a =>
    mem_ball.mpr ((pairs a x).trans (by norm_num))
  exact ⟨x, pairs, by rw [whole, image_univ, Subtype.range_coe, Real.diam_Ioo zero_le_one, sub_zero]⟩
abbrev TheOpenUnitIntervalHasUnattainedUnitDiameter := p168_l18_counterexample

theorem p168_l36_counterexample : UniformContinuous (id : ℝ → ℝ) ∧
    IsCompact ({0} : Set ℝ) ∧ ¬ IsCompact (range (id : ℝ → ℝ)) := by
  refine ⟨uniformContinuous_id, isCompact_singleton, fun compact => ?_⟩
  exact (not_bddAbove_univ : ¬ BddAbove (univ : Set ℝ)) (by simpa using compact.bddAbove)
abbrev OneCompactSubsetDoesNotMakeTheWholeRangeCompact := p168_l36_counterexample

theorem example_9_2_5 {n : ℕ} [NeZero n] {S : Set (Euclidean n)}
    (closed : IsClosed S) (bounded : IsBounded S) {g : S → Y} (continuous : Continuous g) :
    IsCompact S ∧ UniformContinuous g ∧ IsCompact (range g) := by
  have compact := isCompact_of_isClosed_isBounded closed bounded
  letI := isCompact_iff_compactSpace.mp compact
  exact ⟨compact, CompactSpace.uniformContinuous_of_continuous continuous,
    isCompact_range continuous⟩
abbrev ContinuousClosedBoundedEuclideanImagesAreCompact := @example_9_2_5

theorem p169_l28 {n : ℕ} [NeZero n] {D : Set (Euclidean n)} {g : D → Y} {A : Set D}
    (uniform : UniformContinuous g) (bounded : IsBounded A) : IsBounded (g '' A) :=
  ((totalOnSubtype (fun _ bound => bound.isCompact_closure.totallyBounded.subset
    subset_closure) D A bounded).image uniform).isBounded
abbrev UniformImagesOfBoundedEuclideanSubsetsStayBounded := @p169_l28

end OSearcoid.MetricSpaces.Chapter09
