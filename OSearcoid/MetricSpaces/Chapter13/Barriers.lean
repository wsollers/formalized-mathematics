import OSearcoid.MetricSpaces.Chapter13.Stronger
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Filter Metric Chapter01 Chapter04 Chapter06 Chapter07 Chapter10
open scoped Topology
variable {X : Type*} [original : MetricSpace X]

theorem p247_l05 (f : X → ℝ) :
    LipschitzStronger (exercise_1_16 (metricDist X) f).toSpace original :=
  unitComparison fun _ _ => le_add_of_nonneg_right (abs_nonneg _)
abbrev AddingAnObservationDominatesTheOldDistance := @p247_l05

theorem example_13_1_9 {f : X → ℝ} (regular : Continuous f) :
    TopologicallyEquivalent (exercise_1_16 (metricDist X) f).toSpace original := by
  refine definition_13_1_2_equivalent.mpr
    ⟨theorem_13_2_2_i (theorem_13_3_2_i (p247_l05 f)), theorem_13_1_1_i.mpr ?_⟩
  intro x ε positive
  obtain ⟨δ, above, controls⟩ := Metric.continuous_iff.mp regular x _ (half_pos positive)
  refine ⟨min δ (ε/2), lt_min above (half_pos positive), fun y near => ?_⟩
  obtain ⟨short, small⟩ := lt_min_iff.mp near
  change dist y x + |f y - f x| < ε
  have image := controls y short
  rw [Real.dist_eq] at image
  linarith
abbrev ContinuousObservationsDoNotChangeTheTopology := @example_13_1_9

theorem p248_l04 {U : Set X} (opened : IsOpen U) (proper : Uᶜ.Nonempty) :
    Continuous (p184_l33 U) :=
  ((continuous_infDist_pt Uᶜ).comp continuous_subtype_val).inv₀ fun x =>
    ((opened.isClosed_compl.notMem_iff_infDist_pos proper).mp (not_not.mpr x.property)).ne'
abbrev ReciprocalClearanceIsContinuousInsideAProperOpenSet := @p248_l04

theorem example_13_1_13_open [CompleteSpace X] {U : Set X}
    (opened : IsOpen U) (present : U.Nonempty) (proper : Uᶜ.Nonempty) :
    completeFor (p184_l34 U) ∧ TopologicallyEquivalent (p184_l34 U) (inferInstance : MetricSpace U) :=
  ⟨example_10_3_4 opened present proper, example_13_1_9 (p248_l04 opened proper)⟩
abbrev ReciprocalClearanceCompletesWithoutChangingOpenSets := @example_13_1_13_open

theorem example_13_1_13_failure :
    TopologicallyEquivalent p187_l30 (inferInstance : MetricSpace Chapter09.UpperRay) ∧
    CompleteSpace Chapter09.UpperRay ∧ ¬ completeFor p187_l30 :=
  ⟨corollary_13_1_3_ii.mpr example_10_6_3.2.2, example_10_6_3.1, example_10_6_3.2.1⟩
abbrev CompatibleMetricsCanDisagreeOnCompleteness := example_13_1_13_failure

def weight (n : ℕ) := (1/2 : ℝ)^(n+1)
def charge (a b : ℝ) := dist a b / (1 + dist a b)
def term (f : ℕ → X → ℝ) (x y : X) (n : ℕ) := weight n * charge (f n x) (f n y)
def p307_l07 (f : ℕ → X → ℝ) (x y : X) := dist x y + ∑' n, term f x y n
abbrev DistanceWithDyadicallyCompressedObservations := @p307_l07

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem chargeMetric : IsMetric charge := exercise_1_11 (metricDist ℝ)

theorem termBounds (f : ℕ → X → ℝ) (x y : X) (n : ℕ) :
    0 ≤ term f x y n ∧ term f x y n ≤ weight n := by
  refine ⟨mul_nonneg (weight_pos n).le (chargeMetric.nonneg _ _), ?_⟩
  exact mul_le_of_le_one_right (weight_pos n).le
    ((div_le_one (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg)).mpr
      (le_add_of_nonneg_left zero_le_one))

theorem weightSummable : Summable weight := by
  unfold weight
  simpa only [pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2)

theorem termSummable (f : ℕ → X → ℝ) (x y : X) : Summable (term f x y) :=
  Summable.of_nonneg_of_le (fun n => (termBounds f x y n).1)
    (fun n => (termBounds f x y n).2) weightSummable

theorem p307_l17_lower (f : ℕ → X → ℝ) (x y : X) : dist x y ≤ p307_l07 f x y :=
  le_add_of_nonneg_right (tsum_nonneg fun n => (termBounds f x y n).1)
abbrev TheBarrierDistanceDominatesTheOriginalDistance := @p307_l17_lower

theorem p307_l15 (f : ℕ → X → ℝ) : IsMetric (p307_l07 f) := by
  refine ⟨fun x y => dist_nonneg.trans (p307_l17_lower f x y), ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro zero
      exact dist_eq_zero.mp (le_antisymm ((p307_l17_lower f x y).trans_eq zero) dist_nonneg)
    rintro rfl
    simp [p307_l07, term, charge]
  · intro x y
    unfold p307_l07
    rw [dist_comm x y]
    exact congrArg (dist y x + ·) (tsum_congr fun n => congrArg (weight n * ·)
      (chargeMetric.symm _ _))
  intro x y z
  have bound := (termSummable f x z).tsum_le_tsum (fun n => show term f x z n ≤
      term f x y n + term f y z n from
    (mul_le_mul_of_nonneg_left (chargeMetric.triangle _ (f n y) _) (weight_pos n).le).trans_eq
      (mul_add _ _ _)) ((termSummable f x y).add (termSummable f y z))
  rw [(termSummable f x y).tsum_add (termSummable f y z)] at bound
  unfold p307_l07
  linarith [dist_triangle x y z]
abbrev SummableCompressedObservationsDefineAMetric := @p307_l15

-- Continuity comes from the whole sum because of Errata OSearcoid-058.
theorem p307_l16 {f : ℕ → X → ℝ} (regular : ∀ n, Continuous (f n)) :
    TopologicallyEquivalent (p307_l15 f).toSpace original := by
  refine definition_13_1_2_equivalent.mpr
    ⟨theorem_13_2_2_i (theorem_13_3_2_i (unitComparison (p307_l17_lower f))),
      theorem_13_1_1_i.mpr ?_⟩
  intro x ε positive
  have series : Continuous (fun y => ∑' n, term f y x n) := by
    refine continuous_tsum (f := fun n y => term f y x n) (fun n => ?_) weightSummable ?_
    · have distance := (regular n).dist (continuous_const (y := f n x))
      exact continuous_const.mul (distance.div (continuous_const.add distance)
        fun _ => (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg).ne')
    intro n y
    rw [Real.norm_eq_abs, abs_of_nonneg (termBounds f y x n).1]
    exact (termBounds f y x n).2
  have regularDistance : Continuous (fun y => p307_l07 f y x) :=
    (continuous_id.dist continuous_const).add series
  obtain ⟨δ, above, controls⟩ := Metric.continuous_iff.mp regularDistance x ε positive
  refine ⟨δ, above, fun y near => ?_⟩
  have small := controls y near
  rw [Real.dist_eq, ((p307_l15 f).zero x x).mpr rfl, sub_zero,
    abs_of_nonneg ((p307_l15 f).nonneg y x)] at small
  exact small
abbrev UniformSummabilityPreservesTheOriginalTopology := @p307_l16

theorem p307_l24 (f : ℕ → X → ℝ) (x y : X) (n : ℕ) (large : 1 < dist (f n x) (f n y)) :
    weight n / 2 < p307_l07 f x y := by
  have half : 1/2 < charge (f n x) (f n y) := by
    apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg)).mpr
    linarith
  have lower := (termSummable f x y).le_tsum n fun i _ => (termBounds f x y i).1
  rw [div_eq_mul_one_div]
  exact (mul_lt_mul_of_pos_left half (weight_pos n)).trans_le
    (lower.trans (le_add_of_nonneg_left dist_nonneg))
abbrev OneLargeCoordinateCostsHalfItsWeight := @p307_l24

def clearanceHeight (opens : ℕ → Set X) (n : ℕ) (x : ↥(⋂ n, opens n)) :=
  (infDist x.val (opens n)ᶜ)⁻¹

variable {opens : ℕ → Set X}

theorem p307_l05 (opened : ∀ n, IsOpen (opens n)) (n : ℕ) :
    Continuous (clearanceHeight opens n) := by
  rcases (opens n)ᶜ.eq_empty_or_nonempty with empty | present
  · unfold clearanceHeight
    simp only [empty, infDist_empty, inv_zero]
    exact continuous_const
  exact ((continuous_infDist_pt (opens n)ᶜ).comp continuous_subtype_val).inv₀ fun x =>
    (((opened n).isClosed_compl.notMem_iff_infDist_pos present).mp
      (not_not.mpr (mem_iInter.mp x.property n))).ne'
abbrev ClearanceCoordinatesAreContinuousEvenForWholeSpaceMembers := @p307_l05

theorem p307_l19 (f : ℕ → X → ℝ) {x : ℕ → X}
    (cauchy : cauchyFor (p307_l15 f).toSpace x) : CauchySeq x := by
  have test : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, p307_l07 f (x m) (x n) < ε := by
    letI := (p307_l15 f).toSpace
    exact Metric.cauchySeq_iff.mp cauchy
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  obtain ⟨N, bound⟩ := test ε positive
  exact ⟨N, fun m hm n hn => (p307_l17_lower _ _ _).trans_lt (bound m hm n hn)⟩
abbrev BarrierCauchySequencesAreOriginallyCauchy := @p307_l19

theorem p307_l22 (opened : ∀ n, IsOpen (opens n)) {x : ℕ → ↥(⋂ n, opens n)}
    {z : X} (limit : Tendsto (fun j => (x j).val) atTop (𝓝 z))
    {n : ℕ} (outside : z ∉ opens n) :
    Tendsto (fun j => clearanceHeight opens n (x j)) atTop atTop := by
  have approaches := ((continuous_infDist_pt (s := (opens n)ᶜ)).tendsto z).comp limit
  rw [infDist_zero_of_mem (show z ∈ (opens n)ᶜ from outside)] at approaches
  apply tendsto_inv_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨approaches, Eventually.of_forall fun j =>
    ((opened n).isClosed_compl.notMem_iff_infDist_pos ⟨z, outside⟩).mp
      (not_not.mpr (mem_iInter.mp (x j).property n))⟩
abbrev ExitingAnOpenMemberForcesDivergentClearanceHeights := @p307_l22

theorem p307_l21 (opened : ∀ n, IsOpen (opens n)) {x : ℕ → ↥(⋂ n, opens n)}
    (cauchy : cauchyFor (p307_l15 (clearanceHeight opens)).toSpace x)
    {z : X} (limit : Tendsto (fun j => (x j).val) atTop (𝓝 z)) : z ∈ ⋂ n, opens n := by
  apply mem_iInter.mpr
  intro n
  by_contra outside
  have test : ∃ k, ∀ l ≥ k, p307_l07 (clearanceHeight opens) (x l) (x k) < weight n / 2 := by
    exact (@Metric.cauchySeq_iff' _ ℕ (p307_l15 (clearanceHeight opens)).toSpace.toPseudoMetricSpace
      _ _ x).mp cauchy _ (half_pos (weight_pos n))
  obtain ⟨k, bound⟩ := test
  obtain ⟨l, later, high⟩ := ((eventually_ge_atTop k).and
    ((p307_l22 opened limit outside).eventually
      (eventually_gt_atTop (clearanceHeight opens n (x k) + 1)))).exists
  apply (bound l later).not_ge
  refine (p307_l24 _ _ _ n ?_).le
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)
abbrev AnAmbientLimitOfABarrierCauchySequenceStaysInside := @p307_l21

theorem p307_l25 [CompleteSpace X] (opened : ∀ n, IsOpen (opens n)) :
    completeFor (p307_l15 (clearanceHeight opens)).toSpace := by
  refine (@theorem_10_2_1_iii _ (p307_l15 (clearanceHeight opens)).toSpace).mpr ?_
  intro x cauchy
  have originalCauchy := p307_l19 (clearanceHeight opens) (x := x) cauchy
  have ambientCauchy : CauchySeq (fun j => (x j).val) :=
    isometry_subtype_coe.uniformContinuous.comp_cauchySeq originalCauchy
  obtain ⟨z, limit⟩ := cauchySeq_tendsto_of_complete ambientCauchy
  let inside : ↥(⋂ n, opens n) := ⟨z, p307_l21 opened (x := x) cauchy limit⟩
  exact ⟨inside, (corollary_13_1_3_v.mp (p307_l16 (p307_l05 opened)) x inside).mpr
    (tendsto_subtype_rng.mpr limit)⟩
abbrev TheCompressedClearanceMetricIsComplete := @p307_l25

theorem exercise_13_2 [CompleteSpace X] {family : Set (Set X)} (small : family.Countable)
    (opened : ∀ U ∈ family, IsOpen U) :
    ∃ enhanced : MetricSpace (↥(⋂₀ family)), TopologicallyEquivalent enhanced Subtype.metricSpace ∧
      completeFor enhanced := by
  rcases family.eq_empty_or_nonempty with rfl | present
  · rw [sInter_empty]
    exact ⟨inferInstance, rfl, completeSpace_coe_iff_isComplete.mpr isClosed_univ.isComplete⟩
  obtain ⟨members, rfl⟩ := small.exists_eq_range present
  rw [sInter_range]
  have regular := forall_mem_range.mp opened
  exact ⟨_, p307_l16 (p307_l05 regular), p307_l25 regular⟩
abbrev CountableIntersectionsOfOpenSetsAdmitCompatibleCompleteMetrics := @exercise_13_2

-- Each term is replaced by `t / (1 + t)` because of Errata OSearcoid-040.
theorem example_13_1_13_irrational :
    ∃ enhanced : MetricSpace (↥(Chapter03.rationalLineᶜ)),
      TopologicallyEquivalent enhanced Subtype.metricSpace ∧ completeFor enhanced := by
  have equality : Chapter03.rationalLineᶜ = ⋂ q : ℚ, ({(q : ℝ)}ᶜ : Set ℝ) := by
    ext x; simp [Chapter03.rationalLine, eq_comm]
  rw [equality, ← sInter_range]
  exact exercise_13_2 (countable_range _) (forall_mem_range.mpr fun _ =>
    isClosed_singleton.isOpen_compl)
abbrev IrrationalsAdmitACompatibleCompleteMetric := example_13_1_13_irrational

end OSearcoid.MetricSpaces.Chapter13
