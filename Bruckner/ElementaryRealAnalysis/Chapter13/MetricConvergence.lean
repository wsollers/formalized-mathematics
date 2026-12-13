import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! §13.4. Index `k` represents the book's `k + 1`. For two metrics on the
same carrier we compare the real distance limits of Definition 13.15. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set
open scoped Topology

variable {X : Type*}

abbrev definition_13_15 [MetricSpace X] (u : ℕ → X) (x : X) := Tendsto u atTop (𝓝 x)

abbrev MetricSequenceConvergence := @definition_13_15

theorem definition_13_15_iff [MetricSpace X] (u : ℕ → X) (x : X) :
    definition_13_15 u x ↔ Tendsto (fun k => dist (u k) x) atTop (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

abbrev ConvergenceIffDistanceTendsToZero := @definition_13_15_iff

theorem p832_l31 (u : ℕ → ℝ) (x : ℝ) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => |u k - x|) atTop (𝓝 0) := by
  simpa only [Real.dist_eq] using definition_13_15_iff u x

abbrev RealLimitIffAbsoluteErrorVanishes := p832_l31

theorem note_295 [MetricSpace X] (hd : ∀ x y : X, x ≠ y → dist x y = 1) (x y : X) :
    dist x y < 1 ↔ x = y := by
  by_cases h : x = y
  · simp [h]
  · simp [hd x y h, h]

abbrev UnitBallForDiscreteDistance := @note_295

theorem exercise_13_4_1 [MetricSpace X] (hd : ∀ x y : X, x ≠ y → dist x y = 1)
    (u : ℕ → X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ ∀ᶠ k in atTop, u k = x := by
  refine ⟨fun h => ?_, tendsto_nhds_of_eventually_eq⟩
  exact (Metric.tendsto_nhds.mp h 1 zero_lt_one).mono fun k hk =>
    (note_295 hd _ _).mp hk

abbrev DiscreteConvergenceIsEventualConstancy := @exercise_13_4_1

theorem note_296 {n : ℕ} (x z : Rn n) (i : Fin n) :
    |x i - z i| ≤ dist x z := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x z i

abbrev CoordinateErrorBoundedByEuclideanDistance := @note_296

theorem exercise_13_4_2 {n : ℕ} (u : ℕ → Rn n) (z : Rn n) :
    Tendsto u atTop (𝓝 z) ↔ ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (z i)) := by
  rw [(EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds

abbrev EuclideanSequencesConvergeCoordinatewise := @exercise_13_4_2

theorem example_13_16 (u : ℕ → Rn 2) (z : Rn 2) :
    Tendsto u atTop (𝓝 z) ↔ Tendsto (fun k => u k 0) atTop (𝓝 (z 0)) ∧
      Tendsto (fun k => u k 1) atTop (𝓝 (z 1)) := by
  rw [exercise_13_4_2]
  refine ⟨fun h => ⟨h 0, h 1⟩, fun h i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

abbrev PlaneLimitInTwoCoordinates := example_13_16

theorem p833_l22 (x z : Rn 2) :
    |x 0 - z 0| ≤ dist x z ∧ |x 1 - z 1| ≤ dist x z ∧
      dist x z ≤ |x 0 - z 0| + |x 1 - z 1| := by
  refine ⟨note_296 _ _ _, note_296 _ _ _, ?_⟩
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (x 0 - z 0)) (abs_nonneg (x 1 - z 1))]

abbrev PlaneDistanceBoundsWithCorrectSecondCoordinate := p833_l22

-- The lower bound printed on line 24 uses c where d is needed.
theorem p833_l24_counterexample :
    ∃ x z : Rn 2, ¬ |x 1 - z 0| ≤ dist x z := by
  let z : Rn 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  refine ⟨z, z, ?_⟩
  rw [dist_self]
  change ¬ |(1 : ℝ) - 0| ≤ 0
  norm_num

abbrev WrongCoordinateFailsEvenOnDiagonal := p833_l24_counterexample

theorem p834_l10 [MetricSpace X] {S : Set X} {u : ℕ → S} {x : X}
    (h : Tendsto (fun k => (u k : X)) atTop (𝓝 x)) :
    (∃ z : S, Tendsto u atTop (𝓝 z)) ↔ x ∈ S := by
  constructor
  · rintro ⟨z, hz⟩
    rw [tendsto_nhds_unique h (tendsto_subtype_rng.mp hz)]
    exact z.property
  · exact fun hx => ⟨⟨x, hx⟩, tendsto_subtype_rng.mpr h⟩

abbrev SubspaceLimitMustBelongToSubspace := @p834_l10

def unitFraction13 (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem unitFraction13_tendsto : Tendsto unitFraction13 atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem unitFraction13_mem (k : ℕ) : unitFraction13 k ∈ Icc (0 : ℝ) 1 := by
  unfold unitFraction13
  exact ⟨by positivity, div_le_self zero_le_one (by simp)⟩

theorem unitFraction13_tail_mem (k : ℕ) : unitFraction13 (k + 1) ∈ Ioo (0 : ℝ) 1 := by
  unfold unitFraction13
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul, lt_add_iff_pos_left]
  positivity

def openFractions13 (k : ℕ) : Ioo (0 : ℝ) 1 :=
  ⟨unitFraction13 (k + 1), unitFraction13_tail_mem k⟩

theorem p834_l11 :
    Tendsto unitFraction13 atTop (𝓝 0) ∧
    Tendsto (fun k => (⟨unitFraction13 k, unitFraction13_mem k⟩ : Icc (0 : ℝ) 1))
      atTop (𝓝 ⟨0, left_mem_Icc.mpr zero_le_one⟩) :=
  ⟨unitFraction13_tendsto, tendsto_subtype_rng.mpr unitFraction13_tendsto⟩

abbrev UnitFractionLimitsInLineAndClosedInterval := p834_l11

theorem p834_l16_counterexample : unitFraction13 0 ∉ Ioo (0 : ℝ) 1 := by
  norm_num [unitFraction13]

abbrev FirstUnitFractionIsNotInterior := p834_l16_counterexample

theorem p834_l16_corrected :
    ¬ ∃ x, Tendsto openFractions13 atTop (𝓝 x) := by
  have h : Tendsto (fun k => (openFractions13 k : ℝ)) atTop (𝓝 0) :=
    unitFraction13_tendsto.comp (tendsto_add_atTop_nat 1)
  exact fun hx => (lt_irrefl (0 : ℝ)) ((p834_l10 h).mp hx).1

abbrev UnitFractionTailHasNoOpenIntervalLimit := p834_l16_corrected

section General
variable [MetricSpace X] {u v : ℕ → X} {x y : X}

theorem note_299 (x y z : X) : dist x y ≤ dist x z + dist y z := by
  rw [dist_comm y z]
  exact dist_triangle _ _ _

abbrev TriangleBoundForUniqueness := @note_299

theorem exercise_13_4_6_a (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto u atTop (𝓝 y)) :
    x = y := by
  have h := ((tendsto_const_nhds (x := x)).dist hx).add ((tendsto_const_nhds (x := y)).dist hy)
  have hle := ge_of_tendsto h (Eventually.of_forall fun k => note_299 x y (u k))
  apply dist_eq_zero.mp
  exact le_antisymm (by simpa using hle) dist_nonneg

abbrev UniqueMetricSequenceLimit := @exercise_13_4_6_a

theorem exercise_13_4_6_b (hx : Tendsto u atTop (𝓝 x)) :
    BddAbove (range fun k => dist x (u k)) :=
  ((tendsto_const_nhds (x := x)).dist hx).bddAbove_range

abbrev DistancesToLimitAreBounded := @exercise_13_4_6_b

theorem exercise_13_4_6_c (hx : Tendsto u atTop (𝓝 x)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (u ∘ φ) atTop (𝓝 x) :=
  hx.comp hφ.tendsto_atTop

abbrev MetricSubsequencesKeepTheLimit := @exercise_13_4_6_c

theorem exercise_13_4_7 (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun k => dist (u k) (v k)) atTop (𝓝 (dist x y)) :=
  hx.dist hy

abbrev DistanceBetweenConvergingSequences := @exercise_13_4_7

theorem exercise_13_4_8 (h : Tendsto (fun k => dist (u k) (v k)) atTop (𝓝 0)) :
    (∀ z, Tendsto u atTop (𝓝 z) ↔ Tendsto v atTop (𝓝 z)) ∧
    ((∃ z, Tendsto u atTop (𝓝 z)) ↔ ∃ z, Tendsto v atTop (𝓝 z)) :=
  ⟨fun _ => tendsto_iff_of_dist h, exists_congr fun _ => tendsto_iff_of_dist h⟩

abbrev VanishingSeparationPreservesAllLimits := @exercise_13_4_8

theorem exercise_13_4_18_definition (u : ℕ → X) :
    CauchySeq u ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε :=
  Metric.cauchySeq_iff

abbrev MetricCauchyTailCriterion := @exercise_13_4_18_definition

theorem exercise_13_4_18 (hx : Tendsto u atTop (𝓝 x)) : CauchySeq u :=
  hx.cauchySeq

abbrev EveryMetricLimitGivesACauchySequence := @exercise_13_4_18

end General

theorem note_305_corrected :
    CauchySeq openFractions13 ∧ ¬ ∃ x, Tendsto openFractions13 atTop (𝓝 x) := by
  have h : Tendsto (fun k => (openFractions13 k : ℝ)) atTop (𝓝 0) :=
    unitFraction13_tendsto.comp (tendsto_add_atTop_nat 1)
  exact ⟨Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := fun k => (openFractions13 k : ℝ))).mp h.cauchySeq), p834_l16_corrected⟩

abbrev OpenIntervalCauchySequenceWithoutLimit := note_305_corrected

theorem exercise_13_4_18_converse :
    ¬ ∀ u : ℕ → Ioo (0 : ℝ) 1, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) :=
  fun h => note_305_corrected.2 (h _ note_305_corrected.1)

abbrev CauchyDoesNotEnsureAnOpenIntervalLimit := exercise_13_4_18_converse

-- Pull back the ordinary distance through the permutation exchanging 1 and 2.
theorem p952_l05 :
    ∃ (d : ℝ → ℝ → ℝ) (u v : ℕ → ℝ) (x y : ℝ), MetricLaws d ∧
      Tendsto (fun k => d (u k) x) atTop (𝓝 0) ∧
      Tendsto (fun k => d (v k) y) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k => d (u k + v k) (x + y)) atTop (𝓝 0) := by
  classical
  let e := Equiv.swap (1 : ℝ) 2
  let u := fun k => (openFractions13 k : ℝ)
  have hu : Tendsto u atTop (𝓝 0) := unitFraction13_tendsto.comp (tendsto_add_atTop_nat 1)
  have h0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have h1 : e 1 = 2 := Equiv.swap_apply_left _ _
  have he (k : ℕ) : e (u k) = u k := by
    have hk : u k < 1 := (openFractions13 k).property.2
    exact Equiv.swap_apply_of_ne_of_ne hk.ne (by linarith)
  have he' (k : ℕ) : e (u k + 1) = u k + 1 := by
    have hk : 0 < u k ∧ u k < 1 := (openFractions13 k).property
    exact Equiv.swap_apply_of_ne_of_ne (by linarith) (by linarith)
  refine ⟨fun a b => dist (e a) (e b), u, fun _ => 1, 0, 1, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero.trans e.injective.eq_iff,
      fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  · simpa only [he, h0] using (show Tendsto (fun k => dist (u k) (0 : ℝ)) atTop (𝓝 0)
      from tendsto_iff_dist_tendsto_zero.mp hu)
  · simp only [dist_self]
    exact tendsto_const_nhds
  · simp only [zero_add, he', h1]
    intro h
    have hh : Tendsto (fun k => u k + 1) atTop (𝓝 (2 : ℝ)) :=
      tendsto_iff_dist_tendsto_zero.mpr h
    have hlim := tendsto_nhds_unique (hu.add (tendsto_const_nhds (x := (1 : ℝ)))) hh
    norm_num at hlim

abbrev AdditionCanFailForAnUnrelatedMetric := p952_l05

end Bruckner.ElementaryRealAnalysis.Chapter13
