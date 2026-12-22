import OSearcoid.MetricSpaces.Chapter06.Subspaces
import OSearcoid.MetricSpaces.Chapter06.Subsequences
import OSearcoid.MetricSpaces.Chapter05.Reciprocal
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Filter Metric Chapter01 Chapter02 Chapter04
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {x : ℕ → X} {z : X}

def cauchyFor {E : Type*} (space : MetricSpace E) (x : ℕ → E) : Prop :=
  letI := space
  CauchySeq x

private theorem cauchyForTest {E : Type*} (space : MetricSpace E) (u : ℕ → E) :
    cauchyFor space u ↔ ∀ r > 0, ∃ k, ∀ n ≥ k, space.dist (u n) (u k) < r := by
  letI := space
  exact Metric.cauchySeq_iff' (u := u)

theorem definition_6_8_1 : CauchySeq x ↔ ∀ r > 0, ∃ a : X, ∃ m, SequenceTail x m ⊆ ball a r := by
  constructor
  · intro cauchy r positive
    obtain ⟨m, near⟩ := Metric.cauchySeq_iff'.mp cauchy r positive
    refine ⟨x m, m, ?_⟩
    rintro _ ⟨n, later, rfl⟩
    exact near n later
  intro centers
  apply Metric.cauchySeq_iff.mpr
  intro r positive
  obtain ⟨a, k, contained⟩ := centers (r/2) (half_pos positive)
  refine ⟨k, fun m later n later' => ?_⟩
  have first := mem_ball.mp (contained ⟨m, later, rfl⟩)
  have second := mem_ball.mp (contained ⟨n, later', rfl⟩)
  linarith [dist_triangle_right (x m) (x n) a]
abbrev CauchyByArbitrarilySmallBallsContainingTails := @definition_6_8_1

theorem theorem_6_8_2 (limit : Tendsto x atTop (𝓝 z)) : CauchySeq x :=
  limit.cauchySeq
abbrev EveryConvergentSequenceIsCauchy := @theorem_6_8_2

theorem p111_l34 (cauchy : CauchySeq x) (cluster : subsequenceLimit x z) :
    Tendsto x atTop (𝓝 z) := by
  obtain ⟨selection, increasing, limit⟩ := cluster
  exact tendsto_nhds_of_cauchySeq_of_subseq cauchy increasing.tendsto_atTop limit
abbrev CauchySequenceInheritsItsSubsequenceLimit := @p111_l34

theorem theorem_6_8_3 (cauchy : CauchySeq x) :
    (∃ z, Tendsto x atTop (𝓝 z)) ↔ ∃ z, subsequenceLimit x z := by
  exact ⟨fun ⟨z, limit⟩ => ⟨z, id, strictMono_id, limit⟩,
    fun ⟨z, cluster⟩ => ⟨z, p111_l34 cauchy cluster⟩⟩
abbrev CauchyConvergenceDetectedByASubsequence := @theorem_6_8_3

theorem p112_l12 {a : X} {m : ℕ} {r : ℝ} (positive : 0 < r)
    (cluster : subsequenceLimit x z) (inside : SequenceTail x m ⊆ ball a (r/2)) :
    PointDistance z (ball a (r/2)) = 0 ∧ ball a (r/2) ⊆ closedBall z r := by
  have near := closure_mono inside (theorem_6_7_2_iii.mp cluster m)
  have center := mem_closedBall.mp (closure_ball_subset_closedBall near)
  refine ⟨mem_closure_iff_infEDist_zero.mp near, fun y member => mem_closedBall.mpr ?_⟩
  linarith [mem_ball.mp member, dist_triangle_right y z a]
abbrev AdherentHalfRadiusBallFitsClosedLimitBall := @p112_l12

theorem corollary_6_8_4 (cauchy : CauchySeq x) (divergent : ¬ ∃ z, Tendsto x atTop (𝓝 z))
    {S : Set X} (subset : S ⊆ range x) : IsClosed S :=
  (corollary_6_7_3 (mt (theorem_6_8_3 cauchy).mpr divergent) subset).2
abbrev DivergentCauchyRangeHasOnlyClosedSubsets := @corollary_6_8_4

theorem theorem_6_9_1_i {embedding : X → Y} (copy : Isometry embedding)
    (cauchy : CauchySeq x) : CauchySeq (embedding ∘ x) := by
  simp only [Metric.cauchySeq_iff, Function.comp_apply, copy.dist_eq] at cauchy ⊢
  exact cauchy
abbrev IsometricExtensionPreservesCauchySequences := @theorem_6_9_1_i

theorem theorem_6_9_1_ii {S : Set X} {u : ℕ → S}
    (cauchy : CauchySeq (fun n => (u n).val)) : CauchySeq u := by
  have ambientBounds := Metric.cauchySeq_iff.mp cauchy
  exact Metric.cauchySeq_iff.mpr ambientBounds
abbrev RestrictingToASubspacePreservesCauchySequences := @theorem_6_9_1_ii

theorem p114_l19 {S : Set X} {a : X} {w : S} {r : ℝ} (positive : 0 < r)
    (near : w.val ∈ ball a (r/2)) :
    (Subtype.val ⁻¹' ball a (r/2) : Set S) ⊆ ball w r := by
  intro y inside
  have fits := Chapter05.theorem_5_1_10_iii (half_pos positive) (half_pos positive) near
  rw [add_halves] at fits
  exact fits inside
abbrev RecenterASmallAmbientBallAtASubspaceTerm := @p114_l19

theorem example_6_8_5 : CauchySeq intervalReciprocal ∧ ¬ ∃ z, Tendsto intervalReciprocal atTop (𝓝 z) :=
  ⟨theorem_6_9_1_ii example_6_1_7.cauchySeq, p105_l10⟩
abbrev HalfOpenIntervalHasMissingCauchyLimit := example_6_8_5

theorem p112_l27 (r : Ioc (0 : ℝ) 1) :
    ∃ k, SequenceTail intervalReciprocal k ⊆ ball r r.val := by
  apply tailTest.mpr
  filter_upwards [example_6_1_7.eventually (gt_mem_nhds r.property.1)] with n small
  change dist (reciprocal n) r.val < r.val
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(reciprocalBounds n).1, r.property.1]
abbrev EqualCenterAndRadiusCatchAReciprocalTail := p112_l27

def countsOnRay (n : ℕ) : Chapter05.Ray := ⟨(n : ℝ)+1, mem_Ioi.mpr (by positivity)⟩
def inversesOnRay (n : ℕ) : Chapter05.Ray := ⟨reciprocal n, (reciprocalBounds n).1⟩

theorem question_6_8_7_usual : ¬ CauchySeq countsOnRay ∧ CauchySeq inversesOnRay := by
  refine ⟨?_, theorem_6_9_1_ii example_6_1_7.cauchySeq⟩
  intro cauchy
  obtain ⟨m, near⟩ := Metric.cauchySeq_iff'.mp cauchy 1 zero_lt_one
  have impossible := near (m+1) (Nat.le_succ m)
  change dist (((m+1 : ℕ) : ℝ)+1) ((m : ℝ)+1) < 1 at impossible
  rw [Real.dist_eq, abs_lt] at impossible
  push_cast at impossible
  linarith
abbrev OrdinaryRaySeparatesCountsButNotReciprocals := question_6_8_7_usual

theorem inverseRayTest (x : ℕ → Chapter05.Ray) :
    cauchyFor example_1_1_12.1.toSpace x ↔ CauchySeq (fun n => (x n).val⁻¹) := by
  have criterion : cauchyFor example_1_1_12.1.toSpace x ↔
      ∀ r > 0, ∃ k, ∀ n ≥ k, |(x n).val⁻¹ - (x k).val⁻¹| < r := by
    exact cauchyForTest example_1_1_12.1.toSpace x
  simp only [criterion, Metric.cauchySeq_iff', Real.dist_eq]

theorem question_6_8_7 :
    TopologicallyEquivalent example_1_1_12.1.toSpace (inferInstance : MetricSpace Chapter05.Ray) ∧
    cauchyFor example_1_1_12.1.toSpace countsOnRay ∧
    ¬ cauchyFor example_1_1_12.1.toSpace inversesOnRay := by
  refine ⟨Chapter05.example_5_3_2_topology, (inverseRayTest _).mpr ?_, ?_⟩
  · have same : (fun n => (countsOnRay n).val⁻¹) = reciprocal := by
      funext n
      simp [countsOnRay, reciprocal, one_div]
    rw [same]
    exact example_6_1_7.cauchySeq
  intro cauchy
  apply question_6_8_7_usual.1
  apply theorem_6_9_1_ii
  simpa [inversesOnRay, countsOnRay, reciprocal, one_div] using (inverseRayTest _).mp cauchy
abbrev EquivalentRayMetricsReverseTheTwoCauchyTests := question_6_8_7

theorem exercise_6_10 : (¬ ∃ z, subsequenceLimit intervalReciprocal z) ∧
    IsGLB {r : ℝ | ∃ m n, m ≠ n ∧ r = dist (intervalReciprocal m) (intervalReciprocal n)} 0 := by
  refine ⟨mt (theorem_6_8_3 example_6_8_5.1).mpr p105_l10, ?_, ?_⟩
  · rintro _ ⟨m, n, _, rfl⟩; exact dist_nonneg
  intro r lower
  by_contra! positive
  obtain ⟨k, near⟩ := Metric.cauchySeq_iff'.mp example_6_8_5.1 r positive
  exact (near (k+1) (Nat.le_succ k)).not_ge (lower ⟨k+1, k, Nat.succ_ne_self _, rfl⟩)
abbrev ArbitrarilyCloseDistinctIndicesWithoutSubsequenceLimits := exercise_6_10

section Products
variable {ι : Type*} [Fintype ι] [indices : Nonempty ι] {E : ι → Type*} [∀ i, MetricSpace (E i)]
  {d : (∀ i, E i) → (∀ i, E i) → ℝ}

theorem p115_l07 (conserving : definition_1_6_2 d) (u w : ∀ i, E i) (i : ι) :
    dist (u i) (w i) ≤ dist u w ∧ dist u w ≤ d u w :=
  ⟨dist_le_pi_dist u w i, (conserving.2 u w).1⟩
abbrev TwoStageDistanceBoundForConservingProjections := @p115_l07

include indices in
theorem p115_l14 (conserving : definition_1_6_2 d) (u : ℕ → ∀ i, E i)
    {r : ℝ} (positive : 0 < r) (coordinates : ∀ i, CauchySeq (fun n => u n i)) :
    ∃ (w : ∀ i, E i) (k : ℕ), ∀ n ≥ k,
      (∀ i, dist (u n i) (w i) < r / Fintype.card ι) ∧ d (u n) w < r := by
  have size : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  choose w localTail using fun i => definition_6_8_1.mp (coordinates i)
    (r / Fintype.card ι) (div_pos positive size)
  obtain ⟨k, together⟩ := p106_l22 u w (fun _ => r / Fintype.card ι) localTail
  refine ⟨w, k, fun n later => ?_⟩
  have near (i : ι) : dist (u n i) (w i) < r / Fintype.card ι :=
    together ⟨n, later, rfl⟩ i trivial
  exact ⟨near, p081_l29 conserving positive w (u n) near⟩
abbrev SmallCoordinateBallsSupplyAConservingProductBall := @p115_l14

include indices in
theorem theorem_6_10_1 (conserving : definition_1_6_2 d) (u : ℕ → ∀ i, E i) :
    cauchyFor conserving.1.toSpace u ↔ ∀ i, CauchySeq (fun n => u n i) := by
  have test : cauchyFor conserving.1.toSpace u ↔
      ∀ r > 0, ∃ w, ∃ k, ∀ n ≥ k, d (u n) w < r := by
    have tails := @definition_6_8_1 _ conserving.1.toSpace u
    simp only [SequenceTail, definition_6_1_1, image_subset_iff] at tails
    exact tails
  rw [test]
  constructor
  · intro joint i
    apply definition_6_8_1.mpr
    intro r positive
    obtain ⟨w, k, near⟩ := joint r positive
    refine ⟨w i, k, ?_⟩
    rintro _ ⟨n, later, rfl⟩
    have estimate := p115_l07 conserving (u n) w i
    exact (estimate.1.trans estimate.2).trans_lt (near n later)
  intro coordinates r positive
  obtain ⟨w, k, near⟩ := p115_l14 conserving u positive coordinates
  exact ⟨w, k, fun n later => (near n later).2⟩
abbrev ConservingProductsAreCauchyExactlyCoordinatewise := @theorem_6_10_1

end Products

def singleDistance (a b : Unit → Chapter05.Ray) := |(a ()).val⁻¹ - (b ()).val⁻¹|

theorem singleMetric : IsMetric singleDistance := by
  have inverse := example_1_1_12.1
  exact ⟨fun a b => inverse.nonneg _ _, fun a b =>
    (inverse.zero (a ()) (b ())).trans ⟨fun same => funext fun i => by cases i; exact same,
      fun same => congrFun same ()⟩, fun a b => inverse.symm _ _,
    fun a b c => inverse.triangle (a ()) (b ()) (c ())⟩

theorem example_6_10_2 :
    definition_4_5_2_metric (X := fun _ : Unit => Chapter05.Ray) singleMetric.toSpace ∧
    ¬ definition_1_6_2 singleDistance ∧
    cauchyFor singleMetric.toSpace (fun n _ => countsOnRay n) ∧
    ¬ CauchySeq (fun n => countsOnRay n) := by
  have pull (u : ℕ → Unit → Chapter05.Ray) :
      cauchyFor singleMetric.toSpace u ↔ cauchyFor example_1_1_12.1.toSpace (fun n => u n ()) := by
    exact (cauchyForTest singleMetric.toSpace u).trans
      (cauchyForTest example_1_1_12.1.toSpace (fun n => u n ())).symm
  have counts := (pull (fun n _ => countsOnRay n)).mpr question_6_8_7.2.1
  refine ⟨?_, fun conserving => question_6_8_7_usual.1
    ((theorem_6_10_1 conserving (fun n _ => countsOnRay n)).mp counts ()),
    counts, question_6_8_7_usual.1⟩
  apply Set.ext
  intro U
  rw [boxTopology]
  let trace := (fun x : Chapter05.Ray => fun _ : Unit => x) ⁻¹' U
  have traceOpen (D : MetricSpace Chapter05.Ray) (P : MetricSpace (Unit → Chapter05.Ray))
      (distance : ∀ a b : Unit → Chapter05.Ray, P.dist a b = D.dist (a ()) (b ())) :
      U ∈ MetricTopology P ↔ trace ∈ MetricTopology D := by
    have constant (a : Unit → Chapter05.Ray) : (fun _ : Unit => a ()) = a :=
      funext fun i => by cases i; rfl
    have onTrace (a : Unit → Chapter05.Ray) : a () ∈ trace ↔ a ∈ U := by
      change (fun _ : Unit => a ()) ∈ U ↔ a ∈ U
      rw [constant]
    rw [metricOpensCriterion P, metricOpensCriterion D]
    constructor
    · intro opened x inside
      obtain ⟨r, positive, within⟩ := opened (fun _ => x) inside
      refine ⟨r, positive, fun y near => within (fun _ => y) ?_⟩
      exact (distance (fun _ => y) (fun _ => x)).trans_lt near
    intro opened a inside
    obtain ⟨r, positive, within⟩ := opened (a ()) ((onTrace a).mpr inside)
    refine ⟨r, positive, fun b near => (onTrace b).mp (within (b ()) ?_)⟩
    exact (distance b a).symm.trans_lt near
  rw [traceOpen example_1_1_12.1.toSpace singleMetric.toSpace (fun _ _ => rfl),
    show MetricTopology example_1_1_12.1.toSpace =
      MetricTopology (inferInstance : MetricSpace Chapter05.Ray) from question_6_8_7.1]
  exact (traceOpen inferInstance inferInstance fun a b =>
    le_antisymm (dist_pi_le_iff'.mpr fun i => by cases i; exact le_rfl)
      (dist_le_pi_dist a b ())).symm
abbrev OneFactorInverseProductChangesCauchySequences := example_6_10_2

end OSearcoid.MetricSpaces.Chapter06
