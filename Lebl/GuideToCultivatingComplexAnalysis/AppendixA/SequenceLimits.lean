import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.BoundedSets
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.FunctionDistance
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.ClosureBoundary
import Mathlib.Data.EReal.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*}

/-- A subsequence selects terms in strictly increasing order.
Index n in Lean denotes term n + 1 in the Guide. -/
def IsSubsequence (u v : ℕ → X) : Prop :=
  ∃ indices : ℕ → ℕ, StrictMono indices ∧ v = u ∘ indices

variable [MetricSpace X]

/-- Definition A.3.1. A bound on the range is the same bound
on every term. For the index map, strict increase is equivalent
to the successive inequalities on p. 246. -/
theorem definition_A_3_1 (u : ℕ → X) :
    (BoundedAboutSomePoint (Set.range u) ↔ ∃ p : X, ∃ B : ℝ, ∀ i, dist p (u i) ≤ B) ∧
    ∀ v : ℕ → X, IsSubsequence u v ↔
      ∃ indices : ℕ → ℕ, (∀ i, indices i < indices (i + 1)) ∧ ∀ i, v i = u (indices i) := by
  constructor
  · constructor
    · rintro ⟨p, B, bound⟩
      exact ⟨p, B, fun i => bound (u i) ⟨i, rfl⟩⟩
    · rintro ⟨p, B, bound⟩
      refine ⟨p, B, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact bound i
  · intro v
    constructor
    · rintro ⟨indices, increasing, rfl⟩
      exact ⟨indices, fun i => increasing (Nat.lt_succ_self i), fun _ => rfl⟩
    · rintro ⟨indices, successive, terms⟩
      exact ⟨indices, strictMono_nat_of_lt_succ successive, funext terms⟩
abbrev BoundedRangeAndSubsequences := @definition_A_3_1 -- 245:24-246:6

/-- Convergence in the metric topology, with indices tending
to infinity. -/
abbrev SequenceLimit (u : ℕ → X) (p : X) : Prop :=
  Filter.Tendsto u Filter.atTop (nhds p)

/-- The tail condition on p. 246, written with the distance
as a parameter so the same sequence can be tested in two metrics. -/
def LimitByDistance {Y : Type*} (distance : Y → Y → ℝ) (u : ℕ → Y) (p : Y) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, distance (u n) p < ε

/-- Definition A.3.2. Each positive tolerance gives a ball at
the proposed limit. Conversely, each neighborhood contains
such a ball and hence contains the corresponding tail. -/
theorem definition_A_3_2 {u : ℕ → X} {p : X} :
    SequenceLimit u p ↔ LimitByDistance dist u p := by
  rw [SequenceLimit, Filter.tendsto_def]
  constructor
  · intro converges ε positive
    obtain ⟨M, tail⟩ := Filter.mem_atTop_sets.mp
      (converges (Metric.ball p ε) (Metric.ball_mem_nhds p positive))
    exact ⟨M, fun n later => Metric.mem_ball.mp (tail n later)⟩
  · intro condition U neighborhood
    obtain ⟨ε, positive, inside⟩ := Metric.mem_nhds_iff.mp neighborhood
    obtain ⟨M, tail⟩ := condition ε positive
    apply Filter.mem_atTop_sets.mpr
    exact ⟨M, fun n later => inside (Metric.mem_ball.mpr (tail n later))⟩
abbrev LimitByTails := @definition_A_3_2 -- 246:9-15

/-- A convergent sequence has a limit in the ambient space.
The negation of this condition is divergence. -/
def p246_l16 (u : ℕ → X) : Prop := ∃ p, SequenceLimit u p

/-- Supplied explanation of divergence on p. 246. For each
proposed limit there is one positive tolerance that fails
on every tail. -/
theorem divergence_iff_every_tail_fails (u : ℕ → X) :
    ¬ p246_l16 u ↔ ∀ p : X, ∃ ε : ℝ, 0 < ε ∧
      ∀ M : ℕ, ∃ n ≥ M, ε ≤ dist (u n) p := by
  constructor
  · intro diverges p
    have fails : ¬ LimitByDistance dist u p :=
      fun condition => diverges ⟨p, LimitByTails.mpr condition⟩
    unfold LimitByDistance at fails
    obtain ⟨ε, obstruction⟩ := not_forall.mp fails
    obtain ⟨positive, noTail⟩ := Classical.not_imp.mp obstruction
    refine ⟨ε, positive, ?_⟩
    intro M
    have failure : ¬ ∀ n ≥ M, dist (u n) p < ε :=
      fun tail => noTail ⟨M, tail⟩
    obtain ⟨n, bad⟩ := not_forall.mp failure
    obtain ⟨later, far⟩ := Classical.not_imp.mp bad
    exact ⟨n, later, le_of_not_gt far⟩
  · rintro failures ⟨p, converges⟩
    obtain ⟨ε, positive, misses⟩ := failures p
    obtain ⟨M, close⟩ := LimitByTails.mp converges ε positive
    obtain ⟨n, later, far⟩ := misses M
    exact far.not_gt (close n later)
abbrev ExistenceOfLimit := @p246_l16 -- 246:16-17

/-- Figure A.8, supplied realization on the real line. The
second and the seventh through tenth terms shown are inside
the indicated ball. From the seventh term on, the reciprocal
tail stays inside and approaches zero. -/
theorem p246_l30 :
    ∃ u : ℕ → ℝ, SequenceLimit u 0 ∧
      ∀ n, u n ∈ Metric.ball (0 : ℝ) 1 ↔ n = 1 ∨ 6 ≤ n := by
  let u (n : ℕ) := if n = 1 ∨ 6 ≤ n then 1 / ((n : ℝ) + 1) else (n : ℝ) + 2
  have distance (n : ℕ) (selected : n = 1 ∨ 6 ≤ n) :
      dist (u n) 0 = 1 / ((n : ℝ) + 1) := by
    have positive := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) n) zero_lt_one
    rw [Real.dist_eq, sub_zero, show u n = _ from if_pos selected,
      abs_of_pos (div_pos zero_lt_one positive)]
  refine ⟨u, LimitByTails.mpr ?_, ?_⟩
  · intro ε positive
    obtain ⟨k, small⟩ := exists_nat_one_div_lt positive
    refine ⟨max 6 k, ?_⟩
    intro n late
    obtain ⟨afterSix, afterK⟩ := max_le_iff.mp late
    rw [distance n (.inr afterSix)]
    have denominator := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) k) zero_lt_one
    exact lt_of_le_of_lt (one_div_le_one_div_of_le denominator
      (add_le_add_left (Nat.cast_le.mpr afterK) 1)) small
  · intro n
    rw [Metric.mem_ball]
    constructor
    · intro inside
      by_contra outside
      have large : 1 ≤ (n : ℝ) + 2 :=
        one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg n))
      rw [Real.dist_eq, sub_zero, show u n = _ from if_neg outside] at inside
      exact (large.trans (le_abs_self _)).not_gt inside
    · intro selected
      rw [distance n selected]
      have index : 0 < n := by
        rcases selected with rfl | late
        · exact Nat.zero_lt_one
        · exact lt_of_lt_of_le (by decide : 0 < 6) late
      have larger : 1 < (n : ℝ) + 1 := lt_add_of_pos_left 1 (Nat.cast_pos.mpr index)
      exact (div_lt_one (zero_lt_one.trans larger)).mpr larger
abbrev TailStartingAtSeven := @p246_l30 -- 246:18-30

/-- Proposition A.3.3. At a common index, both distances are
less than half the tolerance. Thus the distance between the
two limits is less than every positive tolerance. -/
theorem proposition_A_3_3 {u : ℕ → X} {p q : X}
    (first : SequenceLimit u p) (second : SequenceLimit u q) : p = q := by
  have close (ε : ℝ) (positive : 0 < ε) : dist q p < ε := by
    obtain ⟨M, nearFirst⟩ := LimitByTails.mp first (ε / 2) (half_pos positive)
    obtain ⟨N, nearSecond⟩ := LimitByTails.mp second (ε / 2) (half_pos positive)
    let n := max M N
    calc
      dist q p ≤ dist q (u n) + dist (u n) p := dist_triangle q (u n) p
      _ < ε / 2 + ε / 2 := by
        rw [dist_comm q (u n)]
        exact add_lt_add (nearSecond n (le_max_right M N)) (nearFirst n (le_max_left M N))
      _ = ε := add_halves ε
  by_contra different
  exact lt_irrefl _ (close _ (dist_pos.mpr (Ne.symm different)))
abbrev UniqueMetricLimit := @proposition_A_3_3 -- 246:31-38

/-- Proposition A.3.4, supplied solution of Exercise A.3.1.
The tail lies within distance one of the limit. Enlarge the
radius successively to include all the earlier terms. -/
theorem proposition_A_3_4 {u : ℕ → X} {p : X} (converges : SequenceLimit u p) :
    BoundedAboutSomePoint (Set.range u) := by
  obtain ⟨M, tail⟩ := LimitByTails.mp converges 1 zero_lt_one
  have finiteBound (m : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ i < m, dist p (u i) ≤ B := by
    induction m with
    | zero => exact ⟨1, le_rfl, fun i early => (Nat.not_lt_zero i early).elim⟩
    | succ m previous =>
      obtain ⟨B, one, bound⟩ := previous
      refine ⟨max B (dist p (u m)), one.trans (le_max_left _ _), ?_⟩
      intro i early
      rcases (Nat.le_of_lt_succ early).eq_or_lt with rfl | earlier
      · exact le_max_right _ _
      exact (bound i earlier).trans (le_max_left _ _)
  obtain ⟨B, one, bound⟩ := finiteBound M
  apply (BoundedRangeAndSubsequences u).1.mpr
  refine ⟨p, B, ?_⟩
  intro i
  rcases lt_or_ge i M with early | late
  · exact bound i early
  rw [dist_comm]
  exact (tail i late).le.trans one
abbrev LimitGivesBound := @proposition_A_3_4 -- 246:40-40

abbrev exercise_A_3_1 := @LimitGivesBound
abbrev BoundConvergentSequence := @exercise_A_3_1 -- 247:3-4

/-- Proposition A.3.5, supplied solution of Exercise A.3.2.
The distances themselves give the required sequence. Conversely,
a tail on which the upper bound is close to zero also puts
the original sequence close to p. -/
theorem proposition_A_3_5 {u : ℕ → X} {p : X} :
    SequenceLimit u p ↔ ∃ a : ℕ → ℝ, (∀ n, dist (u n) p ≤ a n) ∧ SequenceLimit a 0 := by
  constructor
  · intro converges
    refine ⟨fun n => dist (u n) p, fun _ => le_rfl, LimitByTails.mpr ?_⟩
    intro ε positive
    obtain ⟨M, tail⟩ := LimitByTails.mp converges ε positive
    refine ⟨M, ?_⟩
    intro n later
    change dist (dist (u n) p) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact tail n later
  · rintro ⟨a, bound, vanishes⟩
    apply LimitByTails.mpr
    intro ε positive
    obtain ⟨M, tail⟩ := LimitByTails.mp vanishes ε positive
    refine ⟨M, ?_⟩
    intro n later
    have small := tail n later
    rw [Real.dist_eq, sub_zero] at small
    exact lt_of_le_of_lt ((bound n).trans (le_abs_self _)) small
abbrev VanishingUpperBound := @proposition_A_3_5 -- 246:41-47

abbrev exercise_A_3_2 := @VanishingUpperBound
abbrev CharacterizeByErrorSequence := @exercise_A_3_2 -- 247:5-6

/-- Proposition A.3.6, supplied solution of Exercise A.3.3.
An increasing sequence of indices is at least as far along
as its position. To return from a K-tail, add K to the
threshold for that tail. -/
theorem proposition_A_3_6 (u : ℕ → X) (p : X) :
    (SequenceLimit u p → ∀ v, IsSubsequence u v → SequenceLimit v p) ∧
      ∀ K : ℕ, SequenceLimit (fun n => u (n + K)) p → SequenceLimit u p := by
  constructor
  · intro converges v subsequence
    obtain ⟨indices, successive, terms⟩ :=
      (BoundedRangeAndSubsequences u).2 v |>.mp subsequence
    have position (n : ℕ) : n ≤ indices n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n previous => exact Nat.succ_le_of_lt (lt_of_le_of_lt previous (successive n))
    apply LimitByTails.mpr
    intro ε positive
    obtain ⟨M, tail⟩ := LimitByTails.mp converges ε positive
    refine ⟨M, ?_⟩
    intro n later
    rw [terms n]
    exact tail (indices n) (later.trans (position n))
  · intro K converges
    apply LimitByTails.mpr
    intro ε positive
    obtain ⟨M, tail⟩ := LimitByTails.mp converges ε positive
    refine ⟨M + K, ?_⟩
    intro n later
    have close := tail (n - K) (by omega)
    change dist (u (n - K + K)) p < ε at close
    rw [Nat.sub_add_cancel (show K ≤ n by omega)] at close
    exact close
abbrev SubsequencesAndFiniteShifts := @proposition_A_3_6 -- 246:48-51

abbrev exercise_A_3_3 := @SubsequencesAndFiniteShifts
abbrev ProveBothTailRules := @exercise_A_3_3 -- 247:7-8

/-- Example A.3.7, supplied proof using the supremum distance
of Example A.1.6 and the simultaneous estimate of Definition B.1.2.
In the reverse direction take half the tolerance before taking
the supremum, since that last step need only give a weak bound. -/
theorem example_A_3_7 {a b : ℝ} (u : ℕ → IntervalFunctions a b) (f : IntervalFunctions a b) :
    SequenceLimit u f ↔ TendstoUniformly (fun n x => u n x) f Filter.atTop := by
  rw [LimitByTails, Metric.tendstoUniformly_iff]
  constructor
  · intro converges ε positive
    obtain ⟨N, close⟩ := converges ε positive
    apply Filter.eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n later x
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt ((BoundedAbsoluteDifference (u n) f).2 x) (close n later)
  · intro uniform ε positive
    obtain ⟨N, close⟩ := Filter.eventually_atTop.mp (uniform (ε / 2) (half_pos positive))
    refine ⟨N, ?_⟩
    intro n later
    rw [((SegmentSupDistance a b).2 (u n) f).1]
    apply lt_of_le_of_lt _ (half_lt_self positive)
    apply Real.iSup_le _ (half_pos positive).le
    intro x
    have estimate := close n later x
    rw [dist_comm, Real.dist_eq] at estimate
    exact estimate.le
abbrev UniformConvergenceCriterion := @example_A_3_7 -- 247:9-13

/-- The real distance in Exercise A.3.4, truncated at one. -/
def truncatedDistance (x y : ℝ) : ℝ := min 1 |x - y|

open scoped NNReal in
/-- Exercise A.3.4(a), supplied proof using Exercise A.1.2.
If either summand reaches one, that summand alone suffices
after truncation. Otherwise neither summand changes. -/
theorem exercise_A_3_4_a : MetricConditions truncatedDistance := by
  let truncate (t : ℝ≥0) : ℝ := min 1 (t : ℝ)
  have increasing : Monotone truncate := by
    intro s t ordered
    exact min_le_min le_rfl (show (s : ℝ) ≤ t from ordered)
  have nonnegative (t : ℝ≥0) : 0 ≤ truncate t := le_min zero_le_one t.property
  have zero (t : ℝ≥0) : truncate t = 0 ↔ t = 0 := by
    by_cases large : 1 ≤ (t : ℝ)
    · have positive : 0 < (t : ℝ) := zero_lt_one.trans_le large
      have different : t ≠ 0 := by
        intro equal
        rw [equal] at positive
        exact lt_irrefl _ positive
      simp [truncate, min_eq_left large, different]
    · rw [show truncate t = (t : ℝ) from min_eq_right (le_of_not_ge large)]
      exact NNReal.coe_eq_zero
  have subadditive (s t : ℝ≥0) : truncate (s + t) ≤ truncate s + truncate t := by
    have bound : truncate (s + t) ≤ 1 := min_le_left _ _
    rcases le_total 1 (s : ℝ) with large | small
    · have same : truncate s = 1 := min_eq_left large
      rw [same]
      exact bound.trans (le_add_of_nonneg_right (nonnegative t))
    rcases le_total 1 (t : ℝ) with large | small'
    · have same : truncate t = 1 := min_eq_left large
      rw [same]
      exact bound.trans (le_add_of_nonneg_left (nonnegative s))
    unfold truncate
    rw [min_eq_right small, min_eq_right small', NNReal.coe_add]
    exact min_le_right _ _
  have metric := TransformDistance (X := ℝ) increasing nonnegative zero subadditive
  change MetricConditions (fun x y : ℝ => min 1 |x - y|)
  simpa only [truncate, coe_nndist, Real.dist_eq] using metric
abbrev TruncatedRealMetric := @exercise_A_3_4_a -- 247:14-19

/-- Exercise A.3.4(b), supplied proof. Test a truncated limit
at the smaller of one and the requested tolerance. On that tail
the minimum must come from the ordinary distance. -/
theorem exercise_A_3_4_b {u : ℕ → ℝ} {p : ℝ} :
    LimitByDistance truncatedDistance u p ↔ SequenceLimit u p := by
  rw [LimitByTails]
  constructor
  · intro truncated ε positive
    obtain ⟨M, tail⟩ := truncated (min 1 ε) (lt_min zero_lt_one positive)
    refine ⟨M, ?_⟩
    intro n later
    have close := tail n later
    unfold truncatedDistance at close
    rcases min_lt_iff.mp close with impossible | ordinary
    · exact ((min_le_left 1 ε).not_gt impossible).elim
    rw [Real.dist_eq]
    exact lt_of_lt_of_le ordinary (min_le_right _ _)
  · intro ordinary ε positive
    obtain ⟨M, tail⟩ := ordinary ε positive
    refine ⟨M, ?_⟩
    intro n later
    have close := tail n later
    rw [Real.dist_eq] at close
    exact lt_of_le_of_lt (min_le_right 1 _) close
abbrev TruncationPreservesLimits := @exercise_A_3_4_b -- 247:20-21

/-- Exercise A.3.4(c), supplied example. The positive integers
lie within truncated distance one of zero. Every subsequence
is unbounded for the ordinary distance, contradicting part (b)
and Proposition A.3.4 if it were to converge. -/
theorem exercise_A_3_4_c :
    ∃ u : ℕ → ℝ, (∀ n, truncatedDistance 0 (u n) ≤ 1) ∧
      ∀ indices : ℕ → ℕ, StrictMono indices → ∀ p : ℝ,
        ¬ LimitByDistance truncatedDistance (u ∘ indices) p := by
  let u (n : ℕ) := (n : ℝ) + 1
  refine ⟨u, fun _ => min_le_left _ _, ?_⟩
  intro indices increasing p converges
  have ordinary := TruncationPreservesLimits.mp converges
  have bounded := LimitGivesBound ordinary
  obtain ⟨center, B, bound⟩ := (BoundedRangeAndSubsequences (u ∘ indices)).1.mp bounded
  obtain ⟨n, large⟩ := exists_nat_gt (B + center)
  have later : n ≤ indices n := increasing.id_le n
  have farther : B < u (indices n) - center := by
    apply lt_sub_iff_add_lt.mpr
    exact (large.trans_le (Nat.cast_le.mpr later)).trans (lt_add_one _)
  have estimate := bound n
  rw [Function.comp_apply, Real.dist_eq, abs_sub_comm] at estimate
  exact farther.not_ge ((le_abs_self _).trans estimate)
abbrev TruncatedBoundWithoutSubsequence := @exercise_A_3_4_c -- 247:22-22

/-- Exercise A.3.5, supplied proof. An injective reindexing
can visit the finite initial segment before the threshold at
only finitely many positions. Pass beyond all those positions. -/
theorem exercise_A_3_5 {u : ℕ → X} {p : X} (converges : SequenceLimit u p)
    {f : ℕ → ℕ} (injective : Function.Injective f) : SequenceLimit (u ∘ f) p := by
  apply LimitByTails.mpr
  intro ε positive
  obtain ⟨M, tail⟩ := LimitByTails.mp converges ε positive
  have exceptions : (f ⁻¹' Set.Iio M).Finite :=
    (Set.finite_Iio M).preimage injective.injOn
  obtain ⟨last, bound⟩ := exceptions.bddAbove
  refine ⟨last + 1, ?_⟩
  intro n later
  have reached : M ≤ f n := by
    by_contra! early
    have exception : n ∈ f ⁻¹' Set.Iio M := early
    exact (Nat.lt_of_succ_le later).not_ge (bound exception)
  exact tail (f n) reached
abbrev InjectiveIndices := @exercise_A_3_5 -- 247:23-26

/-- Exercise A.3.6, supplied proof. At tolerance one a term
on the tail cannot differ from the limit. This also applies
to the first term of the tail. -/
theorem exercise_A_3_6 {u : ℕ → X} {p : X}
    (unitDistance : ∀ x y : X, x ≠ y → dist x y = 1) (converges : SequenceLimit u p) :
    ∃ K : ℕ, ∀ n ≥ K, u n = u K := by
  obtain ⟨K, close⟩ := LimitByTails.mp converges 1 zero_lt_one
  have atLimit (n : ℕ) (later : K ≤ n) : u n = p := by
    by_contra different
    have near := close n later
    rw [unitDistance (u n) p different] at near
    exact lt_irrefl _ near
  exact ⟨K, fun n later => (atLimit n later).trans (atLimit K le_rfl).symm⟩
abbrev ConstantDiscreteTail := @exercise_A_3_6 -- 247:27-29

/-- Exercise A.3.7, supplied proof. Use the countable family
of rational tuples. Every ball contains a centered box by
Exercise A.2.10. Choose a rational separately in each interval. -/
theorem exercise_A_3_7 (n : ℕ) :
    ∃ S : Set (RealCoordinates n), S.Countable ∧ Dense S := by
  let point (q : Fin n → ℚ) : RealCoordinates n :=
    WithLp.toLp 2 (fun i => (q i : ℝ))
  refine ⟨Set.range point, Set.countable_range point, ?_⟩
  intro x
  apply ApproachFromWithin.mpr
  intro r positive
  have openBall := (BallMarginAndClosedBall x positive).1
  obtain ⟨width, widthPositive, inside⟩ :=
    (CenteredBoxesGenerateTopology _).mp openBall x (Metric.mem_ball_self positive)
  have coordinate (i : Fin n) :
      ∃ q : ℚ, x i - width < (q : ℝ) ∧ (q : ℝ) < x i + width :=
    exists_rat_btwn ((sub_lt_self _ widthPositive).trans (lt_add_of_pos_right _ widthPositive))
  choose q lower upper using coordinate
  refine ⟨point q, inside ?_, ⟨q, rfl⟩⟩
  intro i
  exact ⟨lower i, upper i⟩
abbrev CountableDenseEuclideanSet := @exercise_A_3_7 -- 247:30-32

/-- The shrinking-ball construction on p. 249, also used in
the description of density on p. 247. The Guide numbers the
first ball 1, so term n uses radius 1/(n+1). -/
theorem p249_l22 {s : Set X} {p : X} (nearby : p ∈ closure s) :
    ∃ u : ℕ → X, (∀ n, u n ∈ s ∧ dist p (u n) < 1 / ((n : ℝ) + 1)) ∧ SequenceLimit u p := by
  have choosePoint (n : ℕ) : ∃ x ∈ s, dist x p < 1 / ((n : ℝ) + 1) := by
    have denominator := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) n) zero_lt_one
    obtain ⟨x, near, member⟩ :=
      ApproachFromWithin.mp nearby _ (one_div_pos.mpr denominator)
    exact ⟨x, member, Metric.mem_ball.mp near⟩
  choose u member near using choosePoint
  refine ⟨u, fun n => ⟨member n, (dist_comm _ _).trans_lt (near n)⟩, LimitByTails.mpr ?_⟩
  intro ε positive
  obtain ⟨M, small⟩ := exists_nat_one_div_lt positive
  refine ⟨M, ?_⟩
  intro n later
  have denominator := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) M) zero_lt_one
  have bound := one_div_le_one_div_of_le denominator
    (add_le_add_left (Nat.cast_le.mpr later) 1)
  exact ((near n).trans_le bound).trans small
abbrev ReciprocalApproximationFromWithin := @p249_l22 -- 249:22-25

private theorem sequenceApproaching {s : Set X} {p : X} (nearby : p ∈ closure s) :
    ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ SequenceLimit u p := by
  obtain ⟨u, terms, converges⟩ := ReciprocalApproximationFromWithin nearby
  exact ⟨u, fun n => (terms n).1, converges⟩

/-- Density in Exercise A.3.7, by the shrinking balls used in
Proposition A.3.12. Choose one point of the set in each ball
about the proposed limit. Conversely, any such convergent
sequence supplies a point of the set in every ball. -/
theorem p247_l30 {s : Set X} :
    Dense s ↔ ∀ p : X, ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ SequenceLimit u p := by
  constructor
  · exact fun dense p => sequenceApproaching (dense p)
  · intro sequences p
    obtain ⟨u, member, converges⟩ := sequences p
    apply ApproachFromWithin.mpr
    intro r positive
    obtain ⟨M, tail⟩ := LimitByTails.mp converges r positive
    exact ⟨u M, Metric.mem_ball.mpr (tail M le_rfl), member M⟩
abbrev DensityBySequences := @p247_l30 -- 247:30-31

/-- The coordinate used for a finite point in Exercise A.3.8. -/
def compressReal (x : ℝ) : ℝ := x / (1 + |x|)

/-- Place the two infinite endpoints at −1 and 1. -/
def extendedCoordinate : EReal → ℝ :=
  EReal.rec (motive := fun _ => ℝ) (-1) compressReal 1

/-- Taking absolute differences also specifies the reversed
pairs and distance zero at each endpoint, left implicit on p. 247. -/
def extendedDistance (x y : EReal) : ℝ :=
  |extendedCoordinate x - extendedCoordinate y|

/-- Check the four distance formulas in the opening lines of
Exercise A.3.8, including the sign at the lower endpoint. -/
theorem p247_l33 (x y : ℝ) :
    extendedDistance x y = |compressReal x - compressReal y| ∧
    extendedDistance ⊤ x = |1 - compressReal x| ∧
    extendedDistance ⊥ x = |1 + compressReal x| ∧
    extendedDistance ⊤ ⊥ = 2 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change |(-1 : ℝ) - compressReal x| = |1 + compressReal x|
    have sign : -1 - compressReal x = -(1 + compressReal x) := by ring
    rw [sign, abs_neg]
  · change |(1 : ℝ) - (-1)| = 2
    norm_num
abbrev ExtendedLineDistanceCases := @p247_l33 -- 247:33-60

/-- A finite point has compressed coordinate strictly between
the two endpoints. The positive gap gives the inverse formula. -/
lemma compressedGap (x : ℝ) :
    1 - |compressReal x| = 1 / (1 + |x|) ∧ |compressReal x| < 1 := by
  have positive : 0 < 1 + |x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x)
  have gap : 1 - |compressReal x| = 1 / (1 + |x|) := by
    rw [compressReal, abs_div, abs_of_pos positive]
    calc
      _ = (1 + |x|) / (1 + |x|) - |x| / (1 + |x|) := by rw [div_self positive.ne']
      _ = _ := by rw [← sub_div, add_sub_cancel_right]
  refine ⟨gap, sub_pos.mp ?_⟩
  rw [gap]
  exact one_div_pos.mpr positive

lemma recoverCompressed (x : ℝ) : compressReal x / (1 - |compressReal x|) = x := by
  have positive : 0 < 1 + |x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x)
  rw [(compressedGap x).1, compressReal, div_div_div_cancel_right₀ positive.ne', div_one]

/-- Exercise A.3.8(a), supplied proof. Recover finite points
by dividing each coordinate by its gap from the nearer endpoint.
The two endpoints recover the two infinities. This makes the
coordinate map injective, so Example A.1.2 gives a metric. -/
theorem exercise_A_3_8_a : MetricConditions extendedDistance := by
  let recover (t : ℝ) : EReal :=
    if t = -1 then ⊥ else if t = 1 then ⊤ else ↑(t / (1 - |t|))
  have inverse : Function.LeftInverse recover extendedCoordinate := by
    intro z
    induction z using EReal.rec with
    | bot => simp [extendedCoordinate, recover]
    | top => norm_num [extendedCoordinate, recover]
    | coe x =>
      obtain ⟨lower, upper⟩ := abs_lt.mp (compressedGap x).2
      change recover (compressReal x) = ↑x
      simp only [recover, if_neg lower.ne', if_neg upper.ne, recoverCompressed]
  obtain ⟨nonnegative, separate, symmetric, triangle⟩ := RealLineMetric
  refine ⟨fun x y => nonnegative (extendedCoordinate x) (extendedCoordinate y), ?_, ?_, ?_⟩
  · intro x y
    exact (separate (extendedCoordinate x) (extendedCoordinate y)).trans inverse.injective.eq_iff
  · intro x y
    exact symmetric (extendedCoordinate x) (extendedCoordinate y)
  · intro x y z
    exact triangle (extendedCoordinate x) (extendedCoordinate y) (extendedCoordinate z)
abbrev MetricWithInfiniteEndpoints := @exercise_A_3_8_a -- 247:61-61

/-- Exercise A.3.8(b), supplied proof. Once the real terms
are nonnegative, their distance to the upper endpoint is
the reciprocal of one plus the term. Choose a threshold
making that reciprocal smaller than the tolerance. -/
theorem exercise_A_3_8_b (u : ℕ → ℝ) (escapes : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M ≤ u n) :
    LimitByDistance extendedDistance (fun n => (u n : EReal)) ⊤ := by
  intro ε positive
  obtain ⟨k, small⟩ := exists_nat_one_div_lt positive
  obtain ⟨N, large⟩ := escapes k
  refine ⟨N, ?_⟩
  intro n later
  have lower := large n later
  have nonnegative := (Nat.cast_nonneg k).trans lower
  have sign : 0 ≤ compressReal (u n) :=
    div_nonneg nonnegative (add_nonneg zero_le_one (abs_nonneg _))
  obtain ⟨gap, below⟩ := compressedGap (u n)
  rw [abs_of_nonneg sign] at gap below
  change |compressReal (u n) - 1| < ε
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr below), gap, abs_of_nonneg nonnegative, add_comm]
  have denominator := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) k) zero_lt_one
  exact lt_of_le_of_lt (one_div_le_one_div_of_le denominator (add_le_add_left lower 1)) small
abbrev EscapeToUpperEndpoint := @exercise_A_3_8_b -- 247:62-63

/-- Exercise A.3.8(c), supplied proof. In real coordinates
the distance criterion is ordinary convergence. Use the real
quotient limit law in both directions. The inverse denominator
is nonzero at each finite image by part (a). -/
theorem exercise_A_3_8_c (u : ℕ → ℝ) (p : ℝ) :
    LimitByDistance extendedDistance (fun n => (u n : EReal)) (p : EReal) ↔
      SequenceLimit u p := by
  have criterion :
      LimitByDistance extendedDistance (fun n => (u n : EReal)) (p : EReal) ↔
        SequenceLimit (fun n => compressReal (u n)) (compressReal p) := by
    rw [LimitByTails]
    simp only [LimitByDistance, Real.dist_eq, extendedDistance, extendedCoordinate, EReal.rec_coe]
  rw [criterion]
  constructor
  · intro compressed
    have positive := sub_pos.mpr (compressedGap p).2
    have inverse : ContinuousAt (fun t : ℝ => t / (1 - |t|)) (compressReal p) :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id.abs) positive.ne'
    have recovered := inverse.tendsto.comp compressed
    simpa only [Function.comp_def, recoverCompressed] using recovered
  · intro ordinary
    have positive : 0 < 1 + |p| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
    have forward : ContinuousAt compressReal p :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id.abs) positive.ne'
    exact forward.tendsto.comp ordinary
abbrev OrdinaryLimitsAreFiniteLimits := @exercise_A_3_8_c -- 247:64-65

/-- Exercise A.3.9, supplied proof. If a tolerance fails on
every tail, recursively choose later and later terms failing
that same tolerance. No subsequence of those terms can
converge to the proposed point. -/
theorem exercise_A_3_9 {u : ℕ → X} {p : X} :
    SequenceLimit u p ↔ ∀ indices : ℕ → ℕ, StrictMono indices →
      ∃ further : ℕ → ℕ, StrictMono further ∧ SequenceLimit (u ∘ indices ∘ further) p := by
  constructor
  · intro converges indices increasing
    refine ⟨id, strictMono_id, ?_⟩
    exact (SubsequencesAndFiniteShifts u p).1 converges (u ∘ indices) ⟨indices, increasing, rfl⟩
  · intro refineEvery
    apply LimitByTails.mpr
    intro ε positive
    by_contra noTail
    have missed (M : ℕ) : ∃ n ≥ M, ε ≤ dist (u n) p := by
      have failure : ¬ ∀ n ≥ M, dist (u n) p < ε := fun tail => noTail ⟨M, tail⟩
      obtain ⟨n, bad⟩ := not_forall.mp failure
      obtain ⟨later, far⟩ := Classical.not_imp.mp bad
      exact ⟨n, later, le_of_not_gt far⟩
    choose next later far using missed
    let indices : ℕ → ℕ := Nat.rec (next 0) (fun _ previous => next (previous + 1))
    have increasing : StrictMono indices := by
      apply strictMono_nat_of_lt_succ
      intro n
      exact later (indices n + 1)
    have outside (n : ℕ) : ε ≤ dist (u (indices n)) p := by
      cases n with
      | zero => exact far 0
      | succ n => exact far (indices n + 1)
    obtain ⟨further, _, converges⟩ := refineEvery indices increasing
    obtain ⟨M, close⟩ := LimitByTails.mp converges ε positive
    exact (outside (further M)).not_gt (close M le_rfl)
abbrev AllSubsequencesHaveFurtherLimits := @exercise_A_3_9 -- 247:66-68

theorem p248_l25 {n : ℕ} (x y : RealCoordinates n) (k : Fin n) :
    |x k - y k| ≤ dist x y := by
  rw [(EuclideanDistanceFormula n).2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun i => (x i - y i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ k))
abbrev CoordinateDistanceBound := @p248_l25 -- 248:25-43

theorem p248_l46 {n : ℕ} [NeZero n] (x y : RealCoordinates n) {ε : ℝ} (p : 0 < ε)
    (h : ∀ k, |x k - y k| < ε / Real.sqrt n) : dist x y < ε := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [(EuclideanDistanceFormula n).2,
    Real.sqrt_lt (Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i)) p.le]
  calc
    _ < ∑ _ : Fin n, (ε / Real.sqrt n)^2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      rw [← sq_abs (x i - y i)]
      exact pow_lt_pow_left₀ (h i) (abs_nonneg _) (by decide)
    _ = ε^2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, Real.sq_sqrt hn.le, mul_div_cancel₀ _ hn.ne']
abbrev JointCoordinateTolerance := @p248_l46 -- 248:44-77

/-- Proposition A.3.8. One coordinate contributes at most
the full distance. Conversely, use the largest of the finitely
many thresholds for the tolerance ε / √n. In dimension zero
the sum of squared distances is empty. -/
theorem proposition_A_3_8 {n : ℕ} {u : ℕ → RealCoordinates n} {p : RealCoordinates n} :
    SequenceLimit u p ↔ ∀ i, SequenceLimit (fun j => u j i) (p i) := by
  constructor
  · intro converges i
    apply LimitByTails.mpr
    intro ε positive
    obtain ⟨M, tail⟩ := LimitByTails.mp converges ε positive
    refine ⟨M, ?_⟩
    intro j later
    rw [Real.dist_eq]
    exact (CoordinateDistanceBound (u j) p i).trans_lt (tail j later)
  · intro coordinates
    apply LimitByTails.mpr
    intro ε positive
    by_cases empty : n = 0
    · subst n
      refine ⟨0, fun j _ => ?_⟩
      rw [(EuclideanDistanceFormula 0).2]
      simpa using positive
    haveI : NeZero n := ⟨empty⟩
    have dimension : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
    have tolerance := div_pos positive (Real.sqrt_pos.mpr dimension)
    choose threshold close using
      fun i => LimitByTails.mp (coordinates i) _ tolerance
    refine ⟨Finset.univ.sup threshold, ?_⟩
    intro j later
    apply JointCoordinateTolerance (u j) p positive
    intro i
    have early : threshold i ≤ Finset.univ.sup threshold :=
      Finset.le_sup (f := threshold) (Finset.mem_univ i)
    have estimate := close i j (early.trans later)
    rw [Real.dist_eq] at estimate
    exact estimate
abbrev LimitTupleCoordinates := @proposition_A_3_8 -- 248:3-78

theorem p247_l70 {n : ℕ} (u : ℕ → RealCoordinates n) :
    (∃ p, SequenceLimit u p) ↔ ∀ i, ∃ t, SequenceLimit (fun j => u j i) t := by
  constructor
  · exact fun ⟨p, h⟩ i => ⟨p i, LimitTupleCoordinates.mp h i⟩
  intro h
  choose t ht using h
  exact ⟨WithLp.toLp 2 t, LimitTupleCoordinates.mpr ht⟩
abbrev AssembleCoordinateLimits := @p247_l70 -- 247:70-248:20

/-- Example A.3.9. The complex plane has the Euclidean
distance in the two coordinates used in Proposition A.3.8. -/
theorem example_A_3_9 {u : ℕ → ℂ} {p : ℂ} :
    SequenceLimit u p ↔
      SequenceLimit (fun j => (u j).re) p.re ∧ SequenceLimit (fun j => (u j).im) p.im := by
  let coordinates (z : ℂ) : RealCoordinates 2 := WithLp.toLp 2 ![z.re, z.im]
  have preserve (z w : ℂ) : dist z w = dist (coordinates z) (coordinates w) := by
    rw [PlaneMetricInCoordinates.2, (EuclideanDistanceFormula 2).2, Fin.sum_univ_two]
    rfl
  have identify : SequenceLimit u p ↔
      SequenceLimit (fun j => coordinates (u j)) (coordinates p) := by
    rw [LimitByTails, LimitByTails]
    simp only [LimitByDistance, preserve]
  rw [identify, LimitTupleCoordinates]
  constructor
  · intro limits
    exact ⟨limits 0, limits 1⟩
  · rintro ⟨realPart, imaginaryPart⟩ i
    fin_cases i
    · exact realPart
    · exact imaginaryPart
abbrev RealAndImaginaryLimits := @example_A_3_9 -- 248:79-82

/-- The maximum in Exercise A.3.10. On a nonempty finite
list of coordinates, choose one with the largest absolute
difference. Its value bounds the product distance from above,
and every coordinate difference bounds it from below. -/
theorem p248_l83 {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    IsGreatest (Set.range fun i => |x i - y i|) (dist x y) := by
  have coordinate (i : Fin n) : |x i - y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  constructor
  · obtain ⟨k, _, largest⟩ := Finset.exists_max_image Finset.univ
      (fun i => |x i - y i|) Finset.univ_nonempty
    refine ⟨k, le_antisymm (coordinate k) ?_⟩
    apply (dist_pi_le_iff (abs_nonneg _)).mpr
    intro i
    rw [Real.dist_eq]
    exact largest i (Finset.mem_univ i)
  · rintro _ ⟨i, rfl⟩
    exact coordinate i
abbrev MaximumDistanceAttained := @p248_l83 -- 248:83-89

/-- Supply the metric of the remaining coordinates to the
two-factor construction, then transport its laws along the
map splitting off the first coordinate. -/
private theorem addFirstCoordinate {n : ℕ} (combine : ℝ → ℝ → ℝ)
    (productLaw : ∀ (Y : Type) [MetricSpace Y],
      MetricConditions (fun p q : ℝ × Y => combine (dist p.1 q.1) (dist p.2 q.2)))
    {tailDistance : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (tailLaw : MetricConditions tailDistance)
    {distance : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) → ℝ}
    (split : ∀ x y, distance x y = combine (dist (x 0) (y 0))
      (tailDistance (fun i => x i.succ) (fun i => y i.succ))) :
    MetricConditions distance := by
  let tailMetric : MetricSpace (Fin n → ℝ) :=
    { dist := tailDistance
      dist_self := fun x => (tailLaw.2.1 x x).mpr rfl
      dist_comm := tailLaw.2.2.1
      dist_triangle := tailLaw.2.2.2
      eq_of_dist_eq_zero := fun {x y} => (tailLaw.2.1 x y).mp }
  let parts (x : Fin (n+1) → ℝ) : ℝ × (Fin n → ℝ) := (x 0, fun i => x i.succ)
  have unique : Function.Injective parts := by
    intro x y same
    funext i
    exact Fin.cases (congrArg Prod.fst same)
      (fun j => congrFun (congrArg Prod.snd same) j) i
  obtain ⟨nonnegative, separate, symmetric, triangle⟩ :=
    @productLaw (Fin n → ℝ) tailMetric
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    rw [split]
    exact nonnegative (parts x) (parts y)
  · intro x y
    rw [split]
    exact (separate (parts x) (parts y)).trans unique.eq_iff
  · intro x y
    rw [split, split y x]
    exact symmetric (parts x) (parts y)
  · intro x y z
    rw [split, split x y, split y z]
    exact triangle (parts x) (parts y) (parts z)

/-- Exercise A.3.10(a). Apply the two constructions of Exercise
A.1.3 successively. The maximum in positive dimension was
identified with the product distance in p248_l83. In dimension
zero both distances vanish on the unique tuple. -/
theorem exercise_A_3_10_a (n : ℕ) :
    MetricConditions (fun x y : Fin n → ℝ => ∑ i, |x i - y i|) ∧
    MetricConditions (dist (α := Fin n → ℝ)) := by
  induction n with
  | zero =>
    have base (d : (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ) (diagonal : ∀ x, d x x = 0) :
        MetricConditions d := by
      have vanishes (x y) : d x y = 0 := by
        rw [Subsingleton.elim y x, diagonal]
      simp [MetricConditions, definition_A_1_1, vanishes]
    exact ⟨base _ (fun x => by simp), base _ dist_self⟩
  | succ n previous =>
    constructor
    · apply addFirstCoordinate (· + ·) (fun Y _ => AddFactorDistances ℝ Y) previous.1
      intro x y
      rw [Fin.sum_univ_succ, Real.dist_eq]
    · apply addFirstCoordinate max (fun Y _ => MaxFactorDistances ℝ Y) previous.2
      intro x y
      apply le_antisymm
      · apply (dist_pi_le_iff (dist_nonneg.trans (le_max_left _ _))).mpr
        intro i
        refine Fin.cases (le_max_left _ _) (fun j => ?_) i
        exact (dist_le_pi_dist (fun k : Fin n => x k.succ)
          (fun k => y k.succ) j).trans (le_max_right _ _)
      · apply max_le (dist_le_pi_dist x y 0)
        exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x y i.succ
abbrev IterateProductDistances := @exercise_A_3_10_a -- 248:90-91

/-- Exercise A.3.10(b). Pass from Euclidean convergence to
a bound on the sum, then to the maximum, then back to the
coordinates of Proposition A.3.8. Using ε/(n+1) as a common
coordinate tolerance also covers the empty tuple. -/
theorem exercise_A_3_10_b {n : ℕ} (u : ℕ → RealCoordinates n) (p : RealCoordinates n) :
    (SequenceLimit u p ↔
      LimitByDistance (fun x y : Fin n → ℝ => ∑ i, |x i - y i|)
        (fun j i => u j i) (fun i => p i)) ∧
    (SequenceLimit u p ↔
      LimitByDistance dist (fun j i => u j i) (fun i => p i)) := by
  let terms (j : ℕ) (i : Fin n) := u j i
  let target (i : Fin n) := p i
  let total (x y : Fin n → ℝ) := ∑ i, |x i - y i|
  have toSum (converges : SequenceLimit u p) : LimitByDistance total terms target := by
    intro ε positive
    have dimension : 0 < (n : ℝ) + 1 := by positivity
    have tolerance := div_pos positive dimension
    choose threshold close using fun i =>
      LimitByTails.mp (LimitTupleCoordinates.mp converges i) _ tolerance
    refine ⟨Finset.univ.sup threshold, ?_⟩
    intro j later
    calc
      total (terms j) target ≤ ∑ _ : Fin n, ε / ((n : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i member
        have early : threshold i ≤ Finset.univ.sup threshold := Finset.le_sup member
        have estimate := close i j (early.trans later)
        rw [Real.dist_eq] at estimate
        exact estimate.le
      _ = n * (ε / ((n : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) tolerance
      _ = ε := mul_div_cancel₀ _ dimension.ne'
  have toMaximum (converges : LimitByDistance total terms target) :
      LimitByDistance dist terms target := by
    intro ε positive
    obtain ⟨M, close⟩ := converges ε positive
    refine ⟨M, ?_⟩
    intro j later
    refine lt_of_le_of_lt ?_ (close j later)
    apply (dist_pi_le_iff ((IterateProductDistances n).1.1 (terms j) target)).mpr
    intro i
    rw [Real.dist_eq]
    exact Finset.single_le_sum (f := fun k => |terms j k - target k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have toEuclidean (converges : LimitByDistance dist terms target) :
      SequenceLimit u p := by
    apply LimitTupleCoordinates.mpr
    intro i
    apply LimitByTails.mpr
    intro ε positive
    obtain ⟨M, close⟩ := converges ε positive
    exact ⟨M, fun j later =>
      (dist_le_pi_dist (terms j) target i).trans_lt (close j later)⟩
  exact ⟨⟨toSum, toEuclidean ∘ toMaximum⟩, ⟨toMaximum ∘ toSum, toEuclidean⟩⟩
abbrev ThreeTupleMetricsSameLimits := @exercise_A_3_10_b -- 248:92-97

/-- Proposition A.3.10. An open neighborhood contains a ball
about the limit. Conversely each such ball of positive radius
is itself an open neighborhood. -/
theorem proposition_A_3_10 {u : ℕ → X} {p : X} :
    SequenceLimit u p ↔ ∀ V : Set X, OpenAroundPoint p V →
      ∃ M, ∀ n ≥ M, u n ∈ V := by
  constructor
  · intro converges V neighborhood
    obtain ⟨ε, positive, inside⟩ :=
      (OpenAndClosedCriteria V).1.mp neighborhood.1 p neighborhood.2
    obtain ⟨M, close⟩ := LimitByTails.mp converges ε positive
    exact ⟨M, fun n later => inside (Metric.mem_ball.mpr (close n later))⟩
  · intro neighborhoods
    apply LimitByTails.mpr
    intro ε positive
    have around : OpenAroundPoint p (Metric.ball p ε) :=
      ⟨(BallMarginAndClosedBall p positive).1, Metric.mem_ball_self positive⟩
    obtain ⟨M, inside⟩ := neighborhoods (Metric.ball p ε) around
    exact ⟨M, fun n later => Metric.mem_ball.mp (inside n later)⟩
abbrev OpenSetsDetermineLimits := @proposition_A_3_10 -- 248:100-249:9

/-- Proposition A.3.11. A limit in the open complement would
force a whole tail of the sequence into that complement. -/
theorem proposition_A_3_11 {s : Set X} {u : ℕ → X} {p : X}
    (closed : IsClosed s) (terms : ∀ n, u n ∈ s) (converges : SequenceLimit u p) :
    p ∈ s := by
  by_contra outside
  have neighborhood : OpenAroundPoint p sᶜ :=
    ⟨(OpenAndClosedCriteria s).2.mp closed, outside⟩
  obtain ⟨M, tail⟩ := OpenSetsDetermineLimits.mp converges sᶜ neighborhood
  exact tail M le_rfl (terms M)
abbrev NoLimitOutsideClosedSet := @proposition_A_3_11 -- 249:11-17

/-- Proposition A.3.12. Choose the terms in shrinking balls
by Proposition A.2.21. For the reverse implication left as
Exercise A.3.11, apply Proposition A.3.11 to the closure. -/
theorem proposition_A_3_12 {s : Set X} {p : X} :
    p ∈ closure s ↔ ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ SequenceLimit u p := by
  refine ⟨sequenceApproaching, ?_⟩
  rintro ⟨u, member, converges⟩
  obtain ⟨closed, contains, _⟩ := ClosureProperties s
  exact NoLimitOutsideClosedSet closed (fun n => contains (member n)) converges
abbrev SequentialClosure := @proposition_A_3_12 -- 249:20-28

/-- Exercise A.3.11 is precisely the reverse direction above. -/
abbrev exercise_A_3_11 {s : Set X} {u : ℕ → X} {p : X}
    (member : ∀ n, u n ∈ s) (converges : SequenceLimit u p) : p ∈ closure s :=
  SequentialClosure.mpr ⟨u, member, converges⟩
abbrev LimitInAmbientClosure := @exercise_A_3_11 -- 249:29-32

/-- Exercise A.3.12. In the discrete space of natural numbers
retain zero and all integers greater than the index. Passing
to the next set removes exactly the chosen term n+1. -/
theorem exercise_A_3_12 : ∃ V : ℕ → Set ℕ, (∀ i, IsOpen (V i)) ∧ Antitone V ∧
    (⋂ i, V i) = {0} ∧ ∃ u, (∀ n, u n ∈ V n) ∧ ¬ SequenceLimit u 0 := by
  let V (n : ℕ) : Set ℕ := {k | k = 0 ∨ n < k}
  have decreasing : StrictAnti V := by
    intro i j earlier
    have subset : V j ⊆ V i := fun _ member => member.imp_right (lt_trans earlier)
    apply (Set.ssubset_iff_of_subset subset).mpr
    have positive : 0 < j := (Nat.zero_le i).trans_lt earlier
    exact ⟨j, Or.inr earlier, fun member =>
      member.elim (Nat.ne_of_gt positive) (lt_irrefl j)⟩
  refine ⟨V, fun _ => isOpen_discrete _, decreasing.antitone, ?_,
    fun n => n + 1, fun n => Or.inr (Nat.lt_succ_self n), ?_⟩
  · ext k
    constructor
    · intro member
      exact (Set.mem_iInter.mp member k).resolve_right (lt_irrefl k)
    · intro atZero
      exact Set.mem_iInter.mpr fun _ => Or.inl atZero
  · intro converges
    have around : OpenAroundPoint (0 : ℕ) {0} := ⟨isOpen_discrete _, rfl⟩
    obtain ⟨M, inside⟩ := OpenSetsDetermineLimits.mp converges {0} around
    exact Nat.succ_ne_zero M (inside M le_rfl)
abbrev NestedOpensAllowEscape := @exercise_A_3_12 -- 249:33-38

/-- Exercise A.3.13. If the limit were outside the closed
set, all indices of visits to it would precede the tail
in the open complement. -/
theorem exercise_A_3_13 {s : Set X} {u : ℕ → X} {p : X}
    (closed : IsClosed s) (converges : SequenceLimit u p)
    (visits : Set.Infinite {n | u n ∈ s}) : p ∈ s := by
  by_contra outside
  have around : OpenAroundPoint p sᶜ :=
    ⟨(OpenAndClosedCriteria s).2.mp closed, outside⟩
  obtain ⟨M, tail⟩ := OpenSetsDetermineLimits.mp converges sᶜ around
  apply visits
  apply (Set.finite_Iio M).subset
  intro n member
  exact lt_of_not_ge fun later => tail n later member
abbrev InfiniteVisitsToClosedSet := @exercise_A_3_13 -- 249:39-40

/-- Exercise A.3.14. All terms lie in the union, so its
closure contains the limit. Membership in a fixed open set
would eventually force the terms into the very sets they
are required to avoid. -/
theorem exercise_A_3_14 {u : ℕ → X} {p : X} {V : ℕ → Set X}
    (openSets : ∀ i, IsOpen (V i)) (growing : ∀ i, V i ⊆ V (i+1))
    (layers : ∀ i, u i ∈ V (i+1) \ V i) (converges : SequenceLimit u p) :
    p ∈ frontier (⋃ i, V i) := by
  have members (i : ℕ) : u i ∈ ⋃ j, V j :=
    Set.mem_iUnion.mpr ⟨i+1, (layers i).1⟩
  rw [(InteriorAndFrontier _).2]
  refine ⟨LimitInAmbientClosure members converges, ?_⟩
  intro inside
  obtain ⟨k, atLimit⟩ := Set.mem_iUnion.mp (interior_subset inside)
  obtain ⟨M, tail⟩ :=
    OpenSetsDetermineLimits.mp converges (V k) ⟨openSets k, atLimit⟩
  have nested : Monotone V := monotone_nat_of_le_succ growing
  have inLayer : u (max k M) ∈ V (max k M) :=
    nested (le_max_left k M) (tail _ (le_max_right k M))
  exact (layers (max k M)).2 inLayer
abbrev GrowingUnionBoundary := @exercise_A_3_14 -- 249:41-45

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
