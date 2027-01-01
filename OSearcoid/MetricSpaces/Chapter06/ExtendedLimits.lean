import OSearcoid.MetricSpaces.Chapter06.Convergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Filter Chapter02
open scoped Topology
variable {x : ℕ → ℝ} {z : ℝ}

def extended (x : ℕ → ℝ) (n : ℕ) : EReal := x n
def upperTail (x : ℕ → ℝ) (m : ℕ) := ⨆ n ≥ m, extended x n
def lowerTail (x : ℕ → ℝ) (m : ℕ) := ⨅ n ≥ m, extended x n

abbrev definition_6_3_1_sup (x : ℕ → ℝ) := limsup (extended x) atTop
abbrev UpperLimit := definition_6_3_1_sup
abbrev definition_6_3_1_inf (x : ℕ → ℝ) := liminf (extended x) atTop
abbrev LowerLimit := definition_6_3_1_inf

theorem p104_l06 (x : ℕ → ℝ) : UpperLimit x = ⨅ n, upperTail x n :=
  limsup_eq_iInf_iSup_of_nat
abbrev UpperLimitAsInfimumOfTailSuprema := p104_l06

theorem p104_l08 (x : ℕ → ℝ) : LowerLimit x = ⨆ n, lowerTail x n :=
  liminf_eq_iSup_iInf_of_nat
abbrev LowerLimitAsSupremumOfTailInfima := p104_l08

theorem exercise_6_3_i (x : ℕ → ℝ) (k : ℕ) :
    UpperLimit x = ⨅ n ≥ k, upperTail x n := by
  rw [p104_l06]
  refine le_antisymm (le_iInf₂ fun n _ => iInf_le _ n) (le_iInf fun n => ?_)
  apply (iInf₂_le (max n k) (le_max_right n k)).trans
  exact iSup₂_le fun m later => le_iSup₂ (f := fun i _ => extended x i) m
    ((le_max_left n k).trans later)
abbrev DroppingEarlyTailSupremaPreservesUpperLimit := exercise_6_3_i

theorem exercise_6_3_ii (x : ℕ → ℝ) (k : ℕ) :
    LowerLimit x = ⨆ n ≥ k, lowerTail x n := by
  rw [p104_l08]
  refine le_antisymm (iSup_le fun n => ?_) (iSup₂_le fun n _ => le_iSup _ n)
  apply le_trans _ (le_iSup₂ (max n k) (le_max_right n k))
  exact le_iInf₂ fun m later => iInf₂_le (f := fun i _ => extended x i) m
    ((le_max_left n k).trans later)
abbrev DroppingEarlyTailInfimaPreservesLowerLimit := exercise_6_3_ii

theorem exercise_6_3_iii (x : ℕ → ℝ) : LowerLimit x ≤ UpperLimit x := liminf_le_limsup
abbrev LowerLimitNeverExceedsUpperLimit := exercise_6_3_iii

theorem notation_6_3_3_top :
    Tendsto x atTop atTop ↔ ∀ s, ∃ m, SequenceTail x m ⊆ Ioi s := by
  simp_rw [tailTest, mem_Ioi]
  exact atTop_basis_Ioi.tendsto_right_iff.trans (by simp)
abbrev EscapeUpwardByStrictRayTails := @notation_6_3_3_top

theorem notation_6_3_3_bot :
    Tendsto x atTop atBot ↔ ∀ s, ∃ m, SequenceTail x m ⊆ Iio s := by
  simp_rw [tailTest, mem_Iio]
  exact atBot_basis_Iio.tendsto_right_iff.trans (by simp)
abbrev EscapeDownwardByStrictRayTails := @notation_6_3_3_bot

theorem theorem_6_3_4 (x : ℕ → ℝ) (limit : EReal) :
    Tendsto (extended x) atTop (𝓝 limit) ↔ LowerLimit x = limit ∧ UpperLimit x = limit :=
  ⟨fun tends => ⟨tends.liminf_eq, tends.limsup_eq⟩,
    fun pair => tendsto_of_liminf_eq_limsup pair.1 pair.2⟩
abbrev ExtendedConvergenceByMatchingExtremalLimits := theorem_6_3_4

theorem p110_l26 : Tendsto x atTop (𝓝 z) ↔ LowerLimit x = z ∧ UpperLimit x = z :=
  EReal.tendsto_coe.symm.trans (theorem_6_3_4 x z)
abbrev FiniteLimitRequiresBothExtremaAtSameReal := @p110_l26

theorem p104_l29 (limit : Tendsto x atTop (𝓝 z)) {r : ℝ} (positive : 0 < r) :
    ∃ k, SequenceTail x k ⊆ Ioo (z-r) (z+r) ∧
      ((z-r : ℝ) : EReal) ≤ lowerTail x k ∧ upperTail x k ≤ ((z+r : ℝ) : EReal) := by
  obtain ⟨k, near⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp limit r positive)
  have bounds (n : ℕ) (later : k ≤ n) : x n ∈ Ioo (z-r) (z+r) := by
    have small := near n later
    rw [Real.dist_eq, abs_lt] at small
    constructor <;> linarith
  exact ⟨k, image_subset_iff.mpr (fun n later => bounds n later),
    le_iInf₂ fun n later => EReal.coe_le_coe_iff.mpr (bounds n later).1.le,
    iSup₂_le fun n later => EReal.coe_le_coe_iff.mpr (bounds n later).2.le⟩
abbrev ConvergenceTrapsBothExtremaOfASingleTail := @p104_l29

theorem p104_l33 {k l : ℕ} {r : ℝ} (lower : ((z-r : ℝ) : EReal) ≤ lowerTail x k)
    (upper : upperTail x l ≤ ((z+r : ℝ) : EReal)) :
    SequenceTail x (max k l) ⊆ Metric.closedBall z r := by
  rintro _ ⟨n, later, rfl⟩
  have low : z-r ≤ x n := EReal.coe_le_coe_iff.mp
    (lower.trans (iInf₂_le n ((le_max_left k l).trans later)))
  have high : x n ≤ z+r := EReal.coe_le_coe_iff.mp
    ((le_iSup₂ n ((le_max_right k l).trans later)).trans upper)
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith
abbrev MaximumOfTwoCutoffsCombinesOneSidedBounds := @p104_l33

theorem exercise_6_6_top : Tendsto x atTop atTop ↔ LowerLimit x = ⊤ := by
  rw [← EReal.tendsto_coe_nhds_top_iff, show (fun n => ((x n : ℝ) : EReal)) = extended x from rfl,
    theorem_6_3_4]
  exact ⟨And.left, fun lower => ⟨lower, top_unique (lower ▸ exercise_6_3_iii x)⟩⟩
abbrev InfiniteLowerLimitDetectsPositiveEscape := @exercise_6_6_top

theorem exercise_6_6_top_sup (escape : Tendsto x atTop atTop) : UpperLimit x = ⊤ :=
  (EReal.tendsto_coe_nhds_top_iff.mpr escape).limsup_eq
abbrev PositiveEscapeAlsoHasInfiniteUpperLimit := @exercise_6_6_top_sup

theorem exercise_6_6_bot : Tendsto x atTop atBot ↔ UpperLimit x = ⊥ := by
  rw [← EReal.tendsto_coe_nhds_bot_iff, show (fun n => ((x n : ℝ) : EReal)) = extended x from rfl,
    theorem_6_3_4]
  exact ⟨And.right, fun upper => ⟨bot_unique (upper ▸ exercise_6_3_iii x), upper⟩⟩
abbrev NegativeInfiniteUpperLimitDetectsNegativeEscape := @exercise_6_6_bot

theorem exercise_6_6_bot_inf (escape : Tendsto x atTop atBot) : LowerLimit x = ⊥ :=
  (EReal.tendsto_coe_nhds_bot_iff.mpr escape).liminf_eq
abbrev NegativeEscapeAlsoHasNegativeInfiniteLowerLimit := @exercise_6_6_bot_inf

theorem p300_l36 (s : ℝ) (escape : Tendsto x atTop atTop) : (s : EReal) ≤ LowerLimit x :=
  le_liminf_of_le (h := (escape.eventually (eventually_ge_atTop s)).mono
    fun _ bound => EReal.coe_le_coe_iff.mpr bound)
abbrev EachRealBoundsTheLowerLimitUnderPositiveEscape := @p300_l36

theorem p300_l39 (s : ℝ) (infinite : LowerLimit x = ⊤) : ∃ m, SequenceTail x m ⊆ Ioi s :=
  notation_6_3_3_top.mp (exercise_6_6_top.mpr infinite) s
abbrev InfiniteLowerLimitSuppliesEveryStrictRayTail := @p300_l39

theorem p110_l15 (upper : UpperLimit x = z) {r : ℝ} (positive : 0 < r) :
    {n | z + r ≤ x n}.Finite := by
  have bound : UpperLimit x < ((z + r : ℝ) : EReal) := by
    rw [upper, EReal.coe_lt_coe_iff]; linarith
  by_contra infinite
  obtain ⟨n, high, low⟩ := ((Nat.frequently_atTop_iff_infinite
    (p := fun n => z+r ≤ x n)).mpr infinite).and_eventually
      (eventually_lt_of_limsup_lt bound) |>.exists
  exact high.not_gt (EReal.coe_lt_coe_iff.mp low)
abbrev FinitelyManyIndicesExceedAnyStrictUpperLimitMargin := @p110_l15

theorem example_6_7_4_sup (upper : UpperLimit x = z) :
    ∃ selection : ℕ → ℕ, StrictMono selection ∧ Tendsto (x ∘ selection) atTop (𝓝 z) := by
  have cluster : MapClusterPt (z : EReal) atTop (extended x) := upper ▸
    (show MapClusterPt (UpperLimit x) atTop (extended x) from MapClusterPt.limsup)
  obtain ⟨selection, increasing, limit⟩ := cluster.tendsto_subseq
  exact ⟨selection, increasing, EReal.tendsto_coe.mp limit⟩
abbrev FiniteUpperLimitOccursOnASubsequence := @example_6_7_4_sup

theorem p110_l17 (upper : UpperLimit x = z) {r : ℝ} (positive : 0 < r) :
    {n | x n ∈ Metric.ball z r}.Infinite ∧ {n | z-r < x n}.Infinite := by
  obtain ⟨selection, increasing, limit⟩ := example_6_7_4_sup upper
  have often : MapClusterPt z atTop x := limit.mapClusterPt.of_comp increasing.tendsto_atTop
  exact ⟨Nat.frequently_atTop_iff_infinite.mp
    (mapClusterPt_iff_frequently.mp often _ (Metric.ball_mem_nhds z positive)),
    Nat.frequently_atTop_iff_infinite.mp
      (mapClusterPt_iff_frequently.mp often _ (lt_mem_nhds (sub_lt_self z positive)))⟩
abbrev InfinitelyManyVisitsNearAndAboveTheUpperLimitMinusAMargin := @p110_l17

theorem example_6_7_4_inf (lower : LowerLimit x = z) :
    ∃ selection : ℕ → ℕ, StrictMono selection ∧ Tendsto (x ∘ selection) atTop (𝓝 z) := by
  have cluster : MapClusterPt (z : EReal) atTop (extended x) := lower ▸
    (show MapClusterPt (LowerLimit x) atTop (extended x) from MapClusterPt.liminf)
  obtain ⟨selection, increasing, limit⟩ := cluster.tendsto_subseq
  exact ⟨selection, increasing, EReal.tendsto_coe.mp limit⟩
abbrev FiniteLowerLimitOccursOnASubsequence := @example_6_7_4_inf

theorem exercise_6_12 {selection : ℕ → ℕ} (increasing : StrictMono selection)
    (limit : Tendsto (x ∘ selection) atTop (𝓝 z)) :
    LowerLimit x ≤ z ∧ (z : EReal) ≤ UpperLimit x := by
  have lifted : Tendsto (extended x ∘ selection) atTop (𝓝 (z : EReal)) :=
    EReal.tendsto_coe.mpr limit
  have cluster := lifted.mapClusterPt.of_comp increasing.tendsto_atTop
  exact ⟨cluster.liminf_le, cluster.le_limsup⟩
abbrev SubsequenceLimitsStayBetweenExtremalLimits := @exercise_6_12

def descending (n : ℕ) : ℝ := -((n : ℝ) + 1)

theorem p104_l39_counterexample (m : ℕ) :
    SequenceTail descending m ≠ {descending m} := by
  intro equality
  have later : descending (m+1) ∈ SequenceTail descending m :=
    mem_image_of_mem _ (Nat.le_succ m)
  rw [equality, mem_singleton_iff] at later
  simp [descending] at later
abbrev NegativeCountingTailIsNotItsFirstSingleton := p104_l39_counterexample

-- The members are `-n`, not `-m`, because of Errata OSearcoid-014.
theorem p104_l39_tail (m : ℕ) : SequenceTail descending m =
    {y | ∃ n ≥ m, y = -((n : ℝ) + 1)} := by
  ext y
  simp [SequenceTail, definition_6_1_1, descending, eq_comm]
abbrev NegativeCountingTailUsesRunningIndex := p104_l39_tail

theorem example_6_3_5 : Tendsto descending atTop atBot ∧
    LowerLimit descending = ⊥ ∧ UpperLimit descending = ⊥ := by
  have escape : Tendsto descending atTop atBot := by
    apply notation_6_3_3_bot.mpr
    intro s
    obtain ⟨m, large⟩ := exists_nat_gt (-s)
    apply tailTest.mpr
    filter_upwards [eventually_ge_atTop m] with n later
    change -((n : ℝ)+1) < s
    linarith [Nat.cast_le (α := ℝ) |>.mpr later]
  exact ⟨escape, exercise_6_6_bot_inf escape, exercise_6_6_bot.mp escape⟩
abbrev NegativeCountingEscapesWithBothExtremaAtBottom := example_6_3_5

theorem p104_l40 (m : ℕ) : upperTail descending m = extended descending m ∧
    lowerTail descending m = ⊥ := by
  refine ⟨le_antisymm (iSup₂_le fun n later => EReal.coe_le_coe_iff.mpr ?_)
    (le_iSup₂ (f := fun n (_ : m ≤ n) => extended descending n) m le_rfl), bot_unique ?_⟩
  · unfold descending
    linarith [Nat.cast_le (α := ℝ) |>.mpr later]
  exact (le_iSup (lowerTail descending) m).trans_eq
    ((p104_l08 descending).symm.trans example_6_3_5.2.1)
abbrev NegativeCountingTailExtrema := p104_l40

end OSearcoid.MetricSpaces.Chapter06
