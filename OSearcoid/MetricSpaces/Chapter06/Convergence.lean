import OSearcoid.MetricSpaces.Chapter04.Discrete
import OSearcoid.MetricSpaces.Chapter02.RealExamples
import OSearcoid.MetricSpaces.Chapter01.Examples
import OSearcoid.MetricSpaces.Chapter05.Neighborhoods
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.Cofinite

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Metric Filter Chapter01 Chapter02 Chapter04
open scoped Topology ENNReal
variable {X : Type*}

def definition_6_1_1 (x : ℕ → X) (m : ℕ) := x '' Ici m
abbrev SequenceTail {X : Type*} := @definition_6_1_1 X

theorem tailTest {x : ℕ → X} {S : Set X} :
    (∃ m, SequenceTail x m ⊆ S) ↔ ∀ᶠ n in atTop, x n ∈ S := by
  rw [eventually_atTop]
  exact exists_congr fun _ => image_subset_iff

theorem laterTail (x : ℕ → X) {m n : ℕ} (order : m ≤ n) :
    SequenceTail x n ⊆ SequenceTail x m := image_mono (Ici_subset_Ici.mpr order)

def convergesFor (space : MetricSpace X) (x : ℕ → X) (z : X) : Prop :=
  letI := space
  Tendsto x atTop (𝓝 z)

section Metric
variable [MetricSpace X] {x : ℕ → X} {z : X}

theorem definition_6_1_3 :
    Tendsto x atTop (𝓝 z) ↔ ∀ U : Set X, IsOpen U → z ∈ U → ∃ m, SequenceTail x m ⊆ U := by
  simp_rw [tailTest]
  refine ⟨fun limit _ opened member => limit.eventually (opened.mem_nhds member), ?_⟩
  intro test
  apply tendsto_def.mpr
  intro S neighborhood
  obtain ⟨U, subset, opened, member⟩ := _root_.mem_nhds_iff.mp neighborhood
  exact (test U opened member).mono fun _ inside => subset inside
abbrev ConvergenceByOpenTails := @definition_6_1_3

def infiniteCore (x : ℕ → X) := ⋂ S : Set ℕ, ⋂ (_ : S.Infinite), closure (x '' S)

theorem theorem_6_1_2_ii : Tendsto x atTop (𝓝 z) ↔ z ∈ infiniteCore x := by
  simp only [infiniteCore, mem_iInter]
  constructor
  · intro limit S infinite
    apply Metric.mem_closure_iff.mpr
    intro radius positive
    have often := (Nat.frequently_atTop_iff_infinite (p := fun n => n ∈ S)).mpr infinite
    obtain ⟨n, selected, near⟩ :=
      (often.and_eventually (Metric.tendsto_nhds.mp limit radius positive)).exists
    exact ⟨x n, mem_image_of_mem x selected, by rwa [dist_comm]⟩
  intro allImages
  apply Metric.tendsto_nhds.mpr
  intro radius positive
  by_contra failure
  have infinite := Nat.frequently_atTop_iff_infinite.mp (not_eventually.mp failure)
  obtain ⟨_, ⟨n, far, rfl⟩, near⟩ :=
    Metric.mem_closure_iff.mp (allImages _ infinite) radius positive
  exact far (by rwa [dist_comm])
abbrev ConvergenceByMembershipInEveryInfiniteImageClosure := @theorem_6_1_2_ii

theorem theorem_6_1_2_i : Tendsto x atTop (𝓝 z) ↔ infiniteCore x = {z} := by
  constructor
  · intro limit
    exact Subset.antisymm (fun _ member => tendsto_nhds_unique
      (theorem_6_1_2_ii.mpr member) limit) (singleton_subset_iff.mpr (theorem_6_1_2_ii.mp limit))
  intro equality
  exact theorem_6_1_2_ii.mpr (by rw [equality]; exact mem_singleton _)
abbrev InfiniteImageClosuresIntersectExactlyAtLimit := @theorem_6_1_2_i

theorem theorem_6_1_2_iii : Tendsto x atTop (𝓝 z) ↔
    ∀ S : Set ℕ, S.Infinite → PointDistance z (x '' S) = 0 := by
  simp only [theorem_6_1_2_ii, infiniteCore, mem_iInter, mem_closure_iff_infEDist_zero,
    PointDistance, definition_2_2_1]
abbrev ConvergenceByZeroDistanceToEveryInfiniteImage := @theorem_6_1_2_iii

theorem theorem_6_1_2_iv : Tendsto x atTop (𝓝 z) ↔
    ∀ r > 0, ∃ m, SequenceTail x m ⊆ ball z r := by
  simp_rw [tailTest, mem_ball]
  exact Metric.tendsto_nhds
abbrev ConvergenceByCenteredBallTails := @theorem_6_1_2_iv

theorem theorem_6_1_2_v : (∀ r > 0, ∃ m, SequenceTail x m ⊆ ball z r) ↔
    ∀ U : Set X, IsOpen U → z ∈ U → ∃ m, SequenceTail x m ⊆ U :=
  theorem_6_1_2_iv.symm.trans definition_6_1_3
abbrev BallAndOpenTailTestsAgree := @theorem_6_1_2_v

theorem p101_l33 (limit : Tendsto x atTop (𝓝 z)) {r : ℝ} (positive : 0 < r) :
    {n | r ≤ dist (x n) z}.Finite := by
  by_contra infinite
  obtain ⟨_, far, near⟩ := ((Nat.frequently_atTop_iff_infinite
    (p := fun n => r ≤ dist (x n) z)).mpr infinite).and_eventually
      (Metric.tendsto_nhds.mp limit r positive) |>.exists
  exact far.not_gt near
abbrev OnlyFinitelyManyIndicesMissACenteredBall := @p101_l33

theorem p101_l53 (limit : Tendsto x atTop (𝓝 z)) {w : X} (different : z ≠ w) :
    ∃ k, SequenceTail x k ⊆ ball z (dist z w / 2) ∧
      ENNReal.ofReal (dist z w / 2) ≤ PointDistance w (ball z (dist z w / 2)) ∧
      w ∉ closure (SequenceTail x k) := by
  have positive := dist_pos.mpr different
  obtain ⟨k, inside⟩ := theorem_6_1_2_iv.mp limit _ (half_pos positive)
  refine ⟨k, inside, le_infEDist.mpr ?_, fun member => ?_⟩
  · intro y near
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    linarith [dist_triangle_right z w y, mem_ball.mp near, dist_comm y z]
  have close := mem_closedBall.mp (closure_ball_subset_closedBall (closure_mono inside member))
  linarith [dist_comm z w]
abbrev HalfSeparationBallExcludesEveryOtherCandidate := @p101_l53

theorem p111_l09 : (∃ z, Tendsto x atTop (𝓝 z)) ↔ (infiniteCore x).Nonempty :=
  exists_congr fun _ => theorem_6_1_2_ii
abbrev NonemptyInfiniteCoreDetectsConvergence := @p111_l09

abbrev p100_l18 (u : ℕ → ℝ) := (∀ n, 0 ≤ u n) ∧ Tendsto u atTop (𝓝 0)
abbrev NonnegativeNullSequence := p100_l18

theorem theorem_6_1_4 : Tendsto x atTop (𝓝 z) ↔
    Tendsto (fun n => dist (x n) z) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero
abbrev ConvergenceByVanishingDistance := @theorem_6_1_4

theorem p102_l09 (m : ℕ) {r : ℝ} (positive : 0 < r) :
    (SequenceTail x m ⊆ ball z r ↔ SequenceTail (fun n => dist (x n) z) m ⊆ Ico 0 r) ∧
    (SequenceTail (fun n => dist (x n) z) m ⊆ Ico 0 r ↔
      SequenceTail (fun n => dist (x n) z) m ⊆ Ioo (-r) r) := by
  have lower (n : ℕ) : -r < dist (x n) z := (neg_neg_of_pos positive).trans_le dist_nonneg
  simp [SequenceTail, definition_6_1_1, image_subset_iff, subset_def, dist_nonneg, lower]
abbrev DistanceTailIntervalsMatchBallContainment := @p102_l09

theorem p102_l16 (z : X) {r : ℝ} (positive : 0 < r) : ({z} : Set X) ⊆ ball z r :=
  singleton_subset_iff.mpr (mem_ball_self positive)
abbrev CenterSingletonFitsEveryPositiveBall := @p102_l16

def p102_l17 (x : ℕ → X) (z : X) := ∃ m, SequenceTail x m = {z}
abbrev EventuallyConstantAt := @p102_l17

theorem singletonTail : p102_l17 x z ↔ ∀ᶠ n in atTop, x n = z := by
  change _ ↔ ∀ᶠ n in atTop, x n ∈ ({z} : Set X)
  rw [← tailTest]
  refine exists_congr fun m => ⟨fun equality => equality.subset, fun subset => ?_⟩
  have member : x m ∈ SequenceTail x m := mem_image_of_mem x (mem_Ici.mpr (le_refl m))
  exact subset.antisymm (singleton_subset_iff.mpr ((mem_singleton_iff.mp (subset member)) ▸ member))

theorem example_6_1_5 (constant : p102_l17 x z) : Tendsto x atTop (𝓝 z) :=
  tendsto_const_nhds.congr' ((singletonTail.mp constant).mono fun _ equal => equal.symm)
abbrev SingletonTailForcesConvergence := @example_6_1_5

theorem example_6_1_5_constant (z : X) :
    p102_l17 (fun _ => z) z ∧ Tendsto (fun _ : ℕ => z) atTop (𝓝 z) :=
  ⟨singletonTail.mpr (Eventually.of_forall fun _ => rfl), tendsto_const_nhds⟩
abbrev ConstantSequencesHaveTheirValueAsLimit := @example_6_1_5_constant

theorem example_6_1_6 [DiscreteTopology X] :
    Tendsto x atTop (𝓝 z) ↔ p102_l17 x z :=
  ⟨fun limit => singletonTail.mpr (limit.eventually
    ((discreteTopology_iff_isOpen_singleton.mp inferInstance z).mem_nhds (mem_singleton _))),
    example_6_1_5⟩
abbrev DiscreteConvergenceRequiresAConstantTail := @example_6_1_6

theorem example_6_1_7 : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
abbrev PositiveIntegerReciprocalsTendToZero := example_6_1_7

theorem theorem_6_2_1 (convergent : ∃ z, Tendsto x atTop (𝓝 z)) :
    ∃! z, Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, limit⟩ := convergent
  exact ⟨z, limit, fun _ other => tendsto_nhds_unique other limit⟩
abbrev MetricSequencesHaveUniqueLimits := @theorem_6_2_1

def definition_6_2_2 (x : ℕ → X) (convergent : ∃ z, Tendsto x atTop (𝓝 z)) : X :=
  Classical.choose convergent
abbrev SequenceLimit := @definition_6_2_2

theorem limitValue (convergent : ∃ z, Tendsto x atTop (𝓝 z)) (limit : Tendsto x atTop (𝓝 z)) :
    definition_6_2_2 x convergent = z := tendsto_nhds_unique (Classical.choose_spec convergent) limit

end Metric

theorem p103_l03 :
    letI : TopologicalSpace Bool := ⊤
    ∃ x : ℕ → Bool, Tendsto x atTop (𝓝 false) ∧ Tendsto x atTop (𝓝 true) := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨fun _ => false, tendsto_const_nhds, ?_⟩
  apply tendsto_def.mpr
  intro S neighborhood
  obtain ⟨U, subset, opened, member⟩ := _root_.mem_nhds_iff.mp neighborhood
  have opened := (TopologicalSpace.isOpen_top_iff U).mp opened
  rcases opened with rfl | rfl
  · exact (notMem_empty _ member).elim
  exact Eventually.of_forall fun _ => subset trivial
abbrev IndiscreteTwoPointSpaceAllowsTwoLimits := p103_l03

theorem p103_l17 : ¬ ∃ z, convergesFor (example_1_1_7 ℝ).toSpace reciprocal z := by
  rintro ⟨z, limit⟩
  have tail := (@definition_6_1_3 ℝ (example_1_1_7 ℝ).toSpace reciprocal z).mp limit
    {z} ((example_4_3_6 ℝ).2.2 {z}).2 (mem_singleton z)
  have stable : ∀ᶠ n in atTop, reciprocal n = z := (tailTest (S := {z})).mp tail
  have usualLimit : Tendsto reciprocal atTop (𝓝 z) := example_6_1_5 (singletonTail.mpr stable)
  have zero := tendsto_nhds_unique usualLimit example_6_1_7
  obtain ⟨n, equal⟩ := stable.exists
  exact (show 0 < reciprocal n by unfold reciprocal; positivity).ne' (equal.trans zero)
abbrev DiscreteRealMetricPreventsReciprocalConvergence := p103_l17

theorem theorem_6_2_3 {first second : MetricSpace X} (same : TopologicallyEquivalent first second)
    (x : ℕ → X) (z : X) : convergesFor first x z ↔ convergesFor second x z :=
  p071_l24 same (fun topology => Tendsto x atTop (@nhds X topology z))
abbrev TopologicallyEquivalentMetricsPreserveSequenceLimits := @theorem_6_2_3

theorem exercise_6_15 : ∃ d : MetricSpace ℝ, ∃ z : ℝ, z ≠ 0 ∧ convergesFor d reciprocal z := by
  classical
  let permutation := Equiv.swap (0 : ℝ) (-1)
  let d := MetricSpace.induced permutation permutation.injective (inferInstance : MetricSpace ℝ)
  refine ⟨d, -1, by norm_num, ?_⟩
  have image : (permutation ∘ reciprocal) = reciprocal := by
    ext n
    have positive : 0 < reciprocal n := by unfold reciprocal; positivity
    exact Equiv.swap_apply_of_ne_of_ne positive.ne' (by linarith)
  have limit : Tendsto (permutation ∘ reciprocal) atTop (𝓝 (permutation (-1))) := by
    rw [image, show permutation (-1) = 0 by simp [permutation]]
    exact example_6_1_7
  refine (@theorem_6_1_2_iv ℝ d reciprocal (-1)).mpr ?_
  intro radius positive
  rw [tailTest]
  have near := Metric.tendsto_nhds.mp limit radius positive
  exact near
abbrev SwappingZeroAndMinusOneMovesTheReciprocalLimit := exercise_6_15

end OSearcoid.MetricSpaces.Chapter06
