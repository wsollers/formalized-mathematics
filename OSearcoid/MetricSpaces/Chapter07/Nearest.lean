import OSearcoid.MetricSpaces.Chapter07.Products
import OSearcoid.MetricSpaces.Chapter02.Nearest
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Filter Bornology Metric Chapter01 Chapter02 Chapter06
open scoped Topology
universe u

def definition_7_11_2 (X : Type u) [MetricSpace X] : Prop :=
  IsEmpty X ∨ ∀ (Y : Type u) [MetricSpace Y] (copy : X → Y), Isometry copy →
    ∀ z : Y, ∃ s, Nearest z (range copy) s
abbrev NearestPointProperty := @definition_7_11_2

def boundedExtraction (X : Type*) [MetricSpace X] :=
  ∀ x : ℕ → X, IsBounded (range x) → ∃ z, subsequenceLimit x z

def accumulationCriterion (X : Type*) [MetricSpace X] :=
  ∀ S : Set X, S.Infinite → IsBounded S → (AccumulationPoints S).Nonempty

variable {X : Type u} [MetricSpace X]

theorem theorem_7_11_1_ii : definition_7_11_2 X ↔
    (Nonempty X → ∀ f : X → ℝ, Pointlike f → ∃ a, ∀ b, f a ≤ f b) :=
  theorem_2_8_3 X
abbrev NearestPointPropertyByPointlikeMinima := @theorem_7_11_1_ii

def penalty (x : ℕ → X) (y : X) := ⨅ n, dist y (x n) + reciprocal n

theorem penaltyLower (x : ℕ → X) (y : X) : 0 ≤ penalty x y :=
  le_ciInf fun n => add_nonneg dist_nonneg (reciprocalBounds n).1.le

theorem penaltyUpper (x : ℕ → X) (y : X) (n : ℕ) :
    penalty x y ≤ dist y (x n) + reciprocal n :=
  ciInf_le ⟨0, forall_mem_range.mpr fun k => add_nonneg dist_nonneg (reciprocalBounds k).1.le⟩ n

theorem p136_l17 (x : ℕ → X) {a : ℝ} (positive : 0 < a)
    (small : ∀ i j, dist (x i) (x j) < 2*a) : Pointlike (fun y => a + penalty x y) := by
  refine ⟨fun y => add_nonneg positive.le (penaltyLower x y), fun p q => ⟨?_, ?_⟩⟩
  · have estimate : penalty x p - dist p q ≤ penalty x q := by
      apply le_ciInf
      intro i
      linarith [penaltyUpper x p i, dist_triangle p q (x i)]
    linarith
  have estimate : dist p q - 2*a - penalty x q ≤ penalty x p := by
    apply le_ciInf
    intro i
    have lower : dist p q - 2*a - (dist p (x i) + reciprocal i) ≤ penalty x q := by
      apply le_ciInf
      intro j
      linarith [small i j, dist_triangle p (x i) q, dist_triangle_right (x i) q (x j),
        (reciprocalBounds i).1, (reciprocalBounds j).1]
    linarith
  linarith
abbrev ShiftedInfimumOfPenalizedDistancesIsPointlike := @p136_l17

theorem p136_l28 (x : ℕ → X) (a : ℝ) :
    IsGLB (range fun y => a + penalty x y) a := by
  refine ⟨by rintro _ ⟨y, rfl⟩; exact le_add_of_nonneg_right (penaltyLower x y), ?_⟩
  intro b lower
  have bound (n : ℕ) : b - a ≤ reciprocal n := by
    have comparison : b ≤ a + penalty x (x n) := lower ⟨x n, rfl⟩
    linarith [penaltyUpper x (x n) n, dist_self (x n)]
  exact sub_nonpos.mp (ge_of_tendsto example_6_1_7 (Eventually.of_forall bound))
abbrev PenalizedProfileHasPrescribedInfimum := @p136_l28

theorem p136_l30 {x : ℕ → X} {z : X} (zero : penalty x z = 0) : subsequenceLimit x z := by
  apply theorem_6_7_2_iii.mpr
  intro k
  apply Metric.mem_closure_iff.mpr
  intro r positive
  have small : penalty x z < min r (reciprocal k) :=
    zero.trans_lt (lt_min positive (reciprocalBounds k).1)
  obtain ⟨n, less⟩ := exists_lt_of_ciInf_lt small
  obtain ⟨close, late⟩ := lt_min_iff.mp less
  have order : k ≤ n := by
    by_contra! earlier
    have larger : reciprocal k ≤ reciprocal n := one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right earlier.le 1)
    linarith [dist_nonneg (x := z) (y := x n)]
  exact ⟨x n, mem_image_of_mem _ order, by linarith [(reciprocalBounds n).1]⟩
abbrev ZeroPenaltyForcesAVisitInEveryTailNeighborhood := @p136_l30

theorem extractionFromNearest (property : definition_7_11_2 X) : boundedExtraction X := by
  intro x bound
  let a := diam (range x) + 1
  have positive : 0 < a := by unfold a; linarith [diam_nonneg (s := range x)]
  have small (i j) : dist (x i) (x j) < 2*a := by
    linarith [show diam (range x) < a from lt_add_one _,
      dist_le_diam_of_mem bound (mem_range_self i) (mem_range_self j)]
  obtain ⟨z, minimum⟩ := theorem_7_11_1_ii.mp property ⟨x 0⟩ _ (p136_l17 x positive small)
  have lower : a + penalty x z ≤ a := (p136_l28 x a).2 (forall_mem_range.mpr minimum)
  exact ⟨z, p136_l30 (by linarith [penaltyLower x z])⟩

theorem p137_l03 [Nonempty X] (f : X → ℝ) (valid : Pointlike f) :
    ∃ x : ℕ → X, (∀ n, f (x n) < sInf (range f) + reciprocal n) ∧
      (∀ n, dist (x n) (x 0) ≤ 2*sInf (range f) + 2) ∧ IsBounded (range x) := by
  have chooseNear (n : ℕ) : ∃ y, f y < sInf (range f) + reciprocal n := by
    obtain ⟨_, ⟨y, rfl⟩, near⟩ := exists_lt_of_csInf_lt (range_nonempty f)
      (lt_add_of_pos_right (sInf (range f)) (reciprocalBounds n).1)
    exact ⟨y, near⟩
  choose x near using chooseNear
  have bound (n : ℕ) : dist (x n) (x 0) ≤ 2*sInf (range f) + 2 := by
    linarith [near n, near 0, (valid.2 (x n) (x 0)).2, (reciprocalBounds n).2,
      (reciprocalBounds 0).2]
  exact ⟨x, near, bound, (isBounded_iff_subset_closedBall (x 0)).mpr
    ⟨_, range_subset_iff.mpr bound⟩⟩
abbrev PointlikeApproximateMinimizersStayInOneBall := @p137_l03

theorem p137_l15 {f : X → ℝ} (valid : Pointlike f) {x : ℕ → X}
    (near : ∀ n, f (x n) < sInf (range f) + reciprocal n) {z : X}
    (cluster : subsequenceLimit x z) : ∀ y, f z ≤ f y := by
  obtain ⟨selection, increasing, limit⟩ := cluster
  have vanish : Tendsto (fun n => reciprocal (selection n) + dist z (x (selection n)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, dist_comm z] using
      (example_6_1_7.comp increasing.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp limit)
  intro y
  apply sub_nonpos.mp
  apply ge_of_tendsto vanish
  refine Eventually.of_forall fun n => ?_
  have lower := csInf_le (show BddBelow (range f) from ⟨0, forall_mem_range.mpr valid.1⟩)
    (mem_range_self y)
  linarith [near (selection n), (valid.2 z (x (selection n))).1]
abbrev EveryClusterPointOfProfileMinimizersMinimizes := @p137_l15

theorem theorem_7_11_1_iv : definition_7_11_2 X ↔ boundedExtraction X := by
  refine ⟨extractionFromNearest, fun extract => theorem_7_11_1_ii.mpr ?_⟩
  intro inhabited f valid
  obtain ⟨x, near, _, bound⟩ := p137_l03 f valid
  obtain ⟨z, cluster⟩ := extract x bound
  exact ⟨z, p137_l15 valid near cluster⟩
abbrev NearestPointsExactlyByBoundedSubsequenceExtraction := @theorem_7_11_1_iv

theorem theorem_7_11_1_i : definition_7_11_2 X ↔ ProperSpace X := by
  rw [theorem_7_11_1_iv]
  constructor
  · intro extract
    refine ⟨fun z r => isCompact_iff_isSeqCompact.mpr ?_⟩
    intro x inside
    obtain ⟨w, selection, increasing, limit⟩ := extract x
      (isBounded_closedBall.subset (range_subset_iff.mpr inside))
    exact ⟨w, isClosed_closedBall.mem_of_tendsto limit
      (Eventually.of_forall fun n => inside (selection n)), selection, increasing, limit⟩
  intro proper x bound
  obtain ⟨z, _, limit⟩ := tendsto_subseq_of_bounded bound (fun n => mem_range_self n)
  exact ⟨z, limit⟩
abbrev UniversalNearestPointPropertyEqualsProperness := @theorem_7_11_1_i

theorem theorem_7_11_1_iii : definition_7_11_2 X ↔ accumulationCriterion X := by
  constructor
  · intro property S infinite bound
    letI := theorem_7_11_1_i.mp property
    obtain ⟨x, _, limit⟩ :=
      bound.isCompact_closure.isCountablyCompact.exists_accPt_of_infinite subset_closure infinite
    rw [accumulation_eq_derivedSet]
    exact ⟨x, limit⟩
  intro accumulation
  apply theorem_7_11_1_iv.mpr
  intro x bound
  by_cases finite : (range x).Finite
  · obtain ⟨z, _, cluster⟩ := finite.isCompact.tendsto_subseq (fun n => mem_range_self n)
    exact ⟨z, cluster⟩
  obtain ⟨z, near⟩ := accumulation _ finite bound
  exact ⟨z, theorem_6_7_2_v.mpr (.inr near)⟩
abbrev NearestPointsByBoundedInfiniteSetAccumulation := @theorem_7_11_1_iii

theorem theorem_7_11_1_v : definition_7_11_2 X ↔ CompleteSpace X ∧ boundedToTotal X := by
  constructor
  · intro property
    letI := theorem_7_11_1_i.mp property
    exact ⟨inferInstance, fun _ bound => bound.isCompact_closure.totallyBounded.subset subset_closure⟩
  rintro ⟨complete, total⟩
  apply theorem_7_11_1_iv.mpr
  intro x bound
  obtain ⟨selection, increasing, cauchy⟩ := example_7_8_4 (total _ bound)
  obtain ⟨z, limit⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨z, selection, increasing, limit⟩
abbrev NearestPointsByCompletenessAndTotalBoundedness := @theorem_7_11_1_v

theorem example_7_11_3 : definition_7_11_2 ℝ := theorem_7_11_1_i.mpr inferInstance
abbrev RealLineHasUniversalNearestPoints := example_7_11_3

theorem p137_l48 : definition_7_11_2 ℝ ∧ ¬ CompactSpace ℝ :=
  ⟨example_7_11_3, fun compact => Chapter01.p026_l54.2.1
    (isCompact_univ (X := ℝ)).isBounded.bddAbove⟩
abbrev UniversalNearestPointsDoNotRequireCompactness := p137_l48

theorem p301_l37 (property : definition_7_11_2 X) {x : ℕ → X} (bound : IsBounded (range x))
    {selection : ℕ → ℕ} (increasing : StrictMono selection) :
    ∃ z, subsequenceLimit (x ∘ selection) z ∧ subsequenceLimit x z := by
  obtain ⟨z, indices, strict, limit⟩ := extractionFromNearest property (x ∘ selection)
    (bound.subset (by rintro _ ⟨n, rfl⟩; exact mem_range_self _))
  exact ⟨z, ⟨_, strict, limit⟩, selection ∘ indices, increasing.comp strict, limit⟩
abbrev EverySubsequenceHasAFurtherParentClusterPoint := @p301_l37

theorem exercise_7_22 (property : definition_7_11_2 X) {x : ℕ → X}
    (bound : IsBounded (range x)) (same : ∀ z w, subsequenceLimit x z → subsequenceLimit x w → z = w) :
    ∃ z, subsequenceLimit x z ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, cluster⟩ := extractionFromNearest property x bound
  refine ⟨z, cluster, Metric.tendsto_nhds.mpr fun r positive => ?_⟩
  by_contra failure
  obtain ⟨selection, increasing, far⟩ := extraction_of_frequently_atTop (not_eventually.mp failure)
  obtain ⟨w, ⟨indices, _, limit⟩, other⟩ := p301_l37 property bound increasing
  obtain rfl := same z w cluster other
  obtain ⟨n, near⟩ := (Metric.tendsto_nhds.mp limit r positive).exists
  exact far (indices n) near
abbrev UniqueSubsequenceLimitForcesBoundedSequenceConvergence := @exercise_7_22

end OSearcoid.MetricSpaces.Chapter07
