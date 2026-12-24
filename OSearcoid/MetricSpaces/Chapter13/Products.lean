import OSearcoid.MetricSpaces.Chapter13.Examples
import OSearcoid.MetricSpaces.Chapter09.Products

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Metric Bornology Chapter01 Chapter04 Chapter06 Chapter07 Chapter09

section Product
variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*} [∀ i, MetricSpace (E i)]
  {d e : (∀ i, E i) → (∀ i, E i) → ℝ}

theorem p254_l17 (conserving : definition_1_6_2 d) (x y : ∀ i, E i) :
    dist x y ≤ d x y ∧ d x y ≤ sumDistance x y ∧
    sumDistance x y ≤ (Fintype.card ι : ℝ) * dist x y := by
  refine ⟨(conserving.2 x y).1, (conserving.2 x y).2, ?_⟩
  calc
    sumDistance x y ≤ ∑ _i : ι, dist x y := Finset.sum_le_sum fun i _ => dist_le_pi_dist x y i
    _ = _ := by simp [nsmul_eq_mul]
abbrev TheSumOfCoordinateDistancesIsAtMostArityTimesTheMaximum := @p254_l17

theorem theorem_13_4_1 (first : definition_1_6_2 d) (second : definition_1_6_2 e) :
    LipschitzEquivalent first.1.toSpace second.1.toSpace := by
  have positive : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have control {a b : (∀ i, E i) → (∀ i, E i) → ℝ} (source : definition_1_6_2 a)
      (target : definition_1_6_2 b) : LipschitzStronger source.1.toSpace target.1.toSpace :=
    ⟨_, positive, fun x y => ((target.2 x y).2.trans (p254_l17 target x y).2.2).trans
      (mul_le_mul_of_nonneg_left (source.2 x y).1 positive.le)⟩
  exact ⟨control first second, control second first⟩
abbrev ConservingMetricsArePairwiseLipschitzEquivalent := @theorem_13_4_1

theorem theorem_13_4_1_square (first : definition_1_6_2 d) :
    LipschitzEquivalent first.1.toSpace ((example_1_6_3 E).2.1.1.toSpace) :=
  theorem_13_4_1 first (example_1_6_3 E).2.1
abbrev EveryConservingMetricIsEquivalentToTheSquareSumDistance := @theorem_13_4_1_square

variable {other : MetricSpace (∀ i, E i)} (base : definition_1_6_2 d)

theorem question_13_4_2_topology (same : TopologicallyEquivalent other base.1.toSpace) :
    definition_4_5_2_metric (X := E) other :=
  Eq.trans same (theorem_4_5_1 base)
abbrev ProductTopologyOnlyNeedsTopologicalEquivalence := @question_13_4_2_topology

theorem question_13_4_2_cauchy (same : UniformlyEquivalent other base.1.toSpace)
    (x : ℕ → ∀ i, E i) :
    cauchyFor other x ↔ ∀ i, CauchySeq (fun n => x n i) :=
  (question_13_2_7_cauchy same x).trans (theorem_6_10_1 base x)
abbrev UniformProductEquivalenceSufficesForTheCoordinateCauchyTest := @question_13_4_2_cauchy

theorem question_13_4_2_bounded (same : LipschitzEquivalent other base.1.toSpace)
    (S : Set (∀ i, E i)) :
    boundedFor other S ↔ ∀ i, IsBounded ((fun x => x i) '' S) :=
  (p253_l11 same S).trans (theorem_7_2_1 base S)
abbrev LipschitzProductEquivalencePreservesTheBoundedProjectionTest := @question_13_4_2_bounded

theorem question_13_4_2_total (same : UniformlyEquivalent other base.1.toSpace)
    (S : Set (∀ i, E i)) :
    totalFor other S ↔ ∀ i, TotallyBounded ((fun x => x i) '' S) :=
  (question_13_2_7_total same S).trans (theorem_7_10_2 base S)
abbrev UniformProductEquivalenceSufficesForTheTotalBoundednessTest := @question_13_4_2_total

theorem question_13_4_2_projection (same : LipschitzEquivalent other base.1.toSpace) (i : ι) :
    lipschitzBetween other inferInstance (fun x : ∀ j, E j => x i) :=
  (summary_13_3_7_domain same _ _).mpr ⟨1, theorem_9_8_1 base i⟩
abbrev ProjectionsRetainSomeLipschitzConstant := @question_13_4_2_projection

theorem question_13_4_2_uniform {Z : Type*} [space : MetricSpace Z]
    (same : UniformlyEquivalent other base.1.toSpace) (f : Z → ∀ i, E i) :
    uniformBetween space other f ↔ ∀ i, UniformContinuous (fun z => f z i) :=
  (question_13_2_7_codomain same space f).trans (theorem_9_8_2_i base f)
abbrev UniformContinuityIntoUniformProductsIsCoordinatewise := @question_13_4_2_uniform

theorem question_13_4_2_lipschitz {Z : Type*} [space : MetricSpace Z]
    (same : LipschitzEquivalent other base.1.toSpace) (f : Z → ∀ i, E i) :
    lipschitzBetween space other f ↔ ∀ i, hasConstant (fun z => f z i) :=
  (summary_13_3_7_codomain same space f).trans (theorem_9_8_2_ii base f)
abbrev LipschitzContinuityIntoLipschitzProductsIsCoordinatewise := @question_13_4_2_lipschitz

variable [∀ i, Nonempty (E i)]

theorem question_13_4_2_bound_to_total (same : LipschitzEquivalent other base.1.toSpace) :
    (∀ S, boundedFor other S → totalFor other S) ↔ ∀ i, boundedToTotal (E i) := by
  simp only [p253_l11 same, question_13_2_7_total (theorem_13_3_2_ii same)]
  exact corollary_7_10_3 base
abbrev BoundedToTotallyBoundedTransfersFactorwiseForLipschitzProducts := @question_13_4_2_bound_to_total

theorem question_13_4_2_tuples (same : LipschitzEquivalent other base.1.toSpace)
    [∀ i, ProperSpace (E i)] :
    ∀ S, boundedFor other S → totalFor other S :=
  (question_13_4_2_bound_to_total base same).mpr fun _ _ bounded =>
    bounded.isCompact_closure.totallyBounded.subset subset_closure
abbrev RealAndComplexTupleBoundsGiveTotalBoundedness := @question_13_4_2_tuples

theorem question_13_4_2_nearest (same : LipschitzEquivalent other base.1.toSpace) :
    nearestFor other ↔ ∀ i, definition_7_11_2 (E i) :=
  (p253_l12 same).trans (theorem_7_13_1 base)
abbrev PropernessTransfersFactorwiseForLipschitzProducts := @question_13_4_2_nearest

theorem question_13_4_2_accumulation (same : LipschitzEquivalent other base.1.toSpace)
    [∀ i, ProperSpace (E i)] : productConclusions other :=
  nearestConsequences ((question_13_4_2_nearest base same).mpr
    fun i => theorem_7_11_1_i.mpr inferInstance)
abbrev ClosedPartsOfLipschitzProductsOfProperSpacesHaveTheAccumulationProperty :=
  @question_13_4_2_accumulation

-- Use the chosen metric throughout, rather than the default topology on a product.
def closedBoundedMapProperty {X : Type*} (space : MetricSpace X) (Y : Type*) [MetricSpace Y] :=
  letI := space
  ∀ S : Set X, IsClosed S → IsBounded S → definition_7_11_2 S ∧
    ∀ f : S → Y, Continuous f → UniformContinuous f

private theorem closedBoundedMaps {X Y : Type*} [space : MetricSpace X] [MetricSpace Y]
    (conclusions : productConclusions space) : closedBoundedMapProperty space Y := by
  intro S closed bounded
  letI : ProperSpace X := theorem_7_11_1_i.mp conclusions.1
  letI := isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded closed bounded)
  exact ⟨(conclusions.2.2 S closed).1, fun _ => CompactSpace.uniformContinuous_of_continuous⟩

theorem question_13_4_2_compact {Y : Type*} [MetricSpace Y]
    (same : LipschitzEquivalent other base.1.toSpace) [∀ i, ProperSpace (E i)] :
    closedBoundedMapProperty other Y :=
  closedBoundedMaps (space := other) (question_13_4_2_accumulation base same)
abbrev ContinuousMapsOnClosedBoundedLipschitzTuplesAreUniform := @question_13_4_2_compact

theorem question_13_4_2_complete (same : UniformlyEquivalent other base.1.toSpace) :
    completeFor other ↔ ∀ i, CompleteSpace (E i) :=
  (completeSpacesAgree same).trans (Chapter10.theorem_10_5_1 base)
abbrev UniformProductEquivalenceSufficesForCompleteness := @question_13_4_2_complete

theorem question_13_4_2_closed (same : LipschitzEquivalent other base.1.toSpace)
    [∀ i, ProperSpace (E i)] : Chapter10.completeAndProper other :=
  Chapter10.fromNearest ((question_13_4_2_nearest base same).mpr
    fun i => theorem_7_11_1_i.mpr inferInstance)
abbrev LipschitzTupleAndMatrixSpacesAndClosedPartsAreCompleteAndProper := @question_13_4_2_closed

end Product

private theorem doublingPreservesLipschitzClass (X : Type*) [space : MetricSpace X] :
    LipschitzEquivalent (scaleMetric (metricDist X) (show (0:ℝ) < 2 by norm_num)).toSpace space := by
  refine ⟨unitComparison (fun x y => ?_), ⟨2, by norm_num, fun x y => ?_⟩⟩
  · change dist x y ≤ 2 * dist x y
    linarith [dist_nonneg (x := x) (y := y)]
  · exact le_refl (2 * dist x y)

theorem p254_l25 :
    ∃ e : MetricSpace (Unit → ℝ),
      LipschitzEquivalent e (inferInstance : MetricSpace (Unit → ℝ)) ∧
      ∃ x y : Unit → ℝ, e.dist x y ≠ dist (x ()) (y ()) := by
  let doubled := scaleMetric (metricDist (Unit → ℝ)) (show (0:ℝ) < 2 by norm_num)
  refine ⟨doubled.toSpace, doublingPreservesLipschitzClass (Unit → ℝ),
    fun _ => 0, fun _ => 1, ?_⟩
  change 2 * dist (fun _ : Unit => (0:ℝ)) (fun _ => 1) ≠ dist (0:ℝ) 1
  have lower : dist (0:ℝ) 1 ≤ dist (fun _ : Unit => (0:ℝ)) (fun _ => 1) :=
    dist_le_pi_dist (fun _ : Unit => (0:ℝ)) (fun _ => 1) ()
  exact ne_of_gt (by linarith [dist_pos.mpr (zero_ne_one : (0:ℝ) ≠ 1)])
abbrev RescalingPreservesLipschitzClassButNotExactSliceDistances := p254_l25

theorem example_13_1_5 :
    let standards := example_1_6_3 (fun _ : Fin 2 => ℝ)
    TopologicallyEquivalent standards.1.1.toSpace standards.2.1.1.toSpace ∧
    TopologicallyEquivalent standards.2.1.1.toSpace standards.2.2.1.toSpace := by
  intro standards
  exact ⟨theorem_13_2_2_ii (theorem_13_3_2_ii (theorem_13_4_1 standards.1 standards.2.1)),
    theorem_13_2_2_ii (theorem_13_3_2_ii (theorem_13_4_1 standards.2.1 standards.2.2))⟩
abbrev TheThreeStandardPlaneDistancesHaveOneTopology := example_13_1_5

theorem p246_l06 {d e : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    (first : definition_1_6_2 (X := fun _ : Fin 2 => ℝ) d)
    (second : definition_1_6_2 (X := fun _ : Fin 2 => ℝ) e)
    (x : Fin 2 → ℝ) {r : ℝ} (positive : 0 < r) :
    ∃ s > 0, ∀ y, d y x < s → e y x < r :=
  theorem_13_1_1_i.mp (theorem_13_2_2_i (theorem_13_3_2_i
    (theorem_13_4_1 first second).1)) x r positive
abbrev EachConservingPlaneBallContainsAConcentricBallForTheOtherDistance := @p246_l06

theorem p254_l34 :
    UniformlyEquivalent (inferInstance : MetricSpace ℕ) unitCounting ∧
    ¬ LipschitzStronger unitCounting (inferInstance : MetricSpace ℕ) ∧
    ¬ (∀ A, boundedFor unitCounting A → totalFor unitCounting A) ∧ ¬ nearestFor unitCounting :=
  ⟨question_13_2_6_bounded.1, fun comparison =>
    question_13_2_6_bounded.2.2 (theorem_13_3_6 comparison question_13_2_6_bounded.2.1),
    fun test => p250_l17.2 (test _ question_13_2_6_bounded.2.1), question_13_2_6_nearest.2⟩
abbrev UniformControlAloneCannotTransferBoundsPropernessOrLipschitzEstimates := p254_l34

end OSearcoid.MetricSpaces.Chapter13
