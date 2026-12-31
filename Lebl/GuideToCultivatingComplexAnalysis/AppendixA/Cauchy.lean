import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.SequenceLimits

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- The common tail in Definition A.4.1, expressed for a
specified distance. Both indices may equal the threshold. -/
def CauchyByDistance {X : Type*} (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ M, ∀ n ≥ M, ∀ k ≥ M, d (u n) (u k) < ε

variable {X : Type*} [MetricSpace X]

/-- Definition A.4.1. A small set in the sequence filter
contains a whole tail. Conversely the set of values on the
given tail is itself such a small set. -/
theorem definition_A_4_1 {u : ℕ → X} :
    CauchySeq u ↔ CauchyByDistance dist u := by
  rw [CauchySeq, Metric.cauchy_iff]
  constructor
  · rintro ⟨_, smallSets⟩ ε positive
    obtain ⟨S, eventual, close⟩ := smallSets ε positive
    obtain ⟨M, tail⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp eventual)
    exact ⟨M, fun n later k further => close (u n) (tail n later) (u k) (tail k further)⟩
  · intro tails
    refine ⟨inferInstance, ?_⟩
    intro ε positive
    obtain ⟨M, close⟩ := tails ε positive
    refine ⟨u '' Set.Ici M, ?_, ?_⟩
    · apply Filter.mem_map.mpr
      exact Filter.mem_atTop_sets.mpr ⟨M, fun n later => ⟨n, later, rfl⟩⟩
    · rintro _ ⟨n, later, rfl⟩ _ ⟨k, further, rfl⟩
      exact close n later k further
abbrev CauchyTailTest := @definition_A_4_1 -- 250:5-8

/-- Proposition A.4.2. Beyond the same threshold both terms
lie within ε/2 of the limit. Apply the triangle inequality
through that limit. -/
theorem proposition_A_4_2 {u : ℕ → X} {p : X} (converges : SequenceLimit u p) :
    CauchySeq u := by
  apply CauchyTailTest.mpr
  intro ε positive
  obtain ⟨M, close⟩ := LimitByTails.mp converges (ε / 2) (half_pos positive)
  refine ⟨M, ?_⟩
  intro n later k further
  calc
    dist (u n) (u k) ≤ dist (u n) p + dist p (u k) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_comm p (u k)]
      exact add_lt_add (close n later) (close k further)
    _ = ε := add_halves ε
abbrev ConvergenceGivesCauchy := @proposition_A_4_2 -- 250:9-12

/-- Definition A.4.3. A supplied verification of the link
between Lebl's sequential definition and Lean's filter definition.
Choose a term in the first n+1 small sets of a Cauchy filter.
Later terms remain in each of those sets. -/
theorem definition_A_4_3 :
    CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ p, SequenceLimit u p := by
  constructor
  · intro complete u cauchy
    exact complete.complete cauchy
  · intro sequences
    constructor
    intro F cauchy
    obtain ⟨proper, smallSets⟩ := Metric.cauchy_iff.mp cauchy
    choose S belongs close using fun n : ℕ =>
      smallSets (1 / ((n : ℝ) + 1)) (by positivity)
    have common (n : ℕ) : ∃ x, ∀ k ≤ n, x ∈ S k := by
      have inFilter : (⋂ k ∈ Set.Iic n, S k) ∈ F :=
        (Filter.biInter_mem (Set.finite_Iic n)).mpr fun k _ => belongs k
      obtain ⟨x, member⟩ := proper.nonempty_of_mem inFilter
      exact ⟨x, fun k earlier => Set.mem_iInter₂.mp member k earlier⟩
    choose u stays using common
    have tailCauchy : CauchySeq u := by
      apply CauchyTailTest.mpr
      intro ε positive
      obtain ⟨M, small⟩ := exists_nat_one_div_lt positive
      refine ⟨M, ?_⟩
      intro n later k further
      exact (close M _ (stays n M later) _ (stays k M further)).trans small
    obtain ⟨p, converges⟩ := sequences u tailCauchy
    refine ⟨p, ?_⟩
    intro V neighborhood
    obtain ⟨ε, positive, inside⟩ := Metric.mem_nhds_iff.mp neighborhood
    obtain ⟨M, small⟩ := exists_nat_one_div_lt (half_pos positive)
    obtain ⟨N, near⟩ := LimitByTails.mp converges _ (half_pos positive)
    apply Filter.mem_of_superset (belongs M)
    intro x member
    apply inside
    apply Metric.mem_ball.mpr
    calc
      dist x p ≤ dist x (u (max M N)) + dist (u (max M N)) p := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
        ((close M x member _ (stays _ M (le_max_left M N))).trans small)
        (near _ (le_max_right M N))
      _ = ε := add_halves ε
abbrev CompletenessBySequences := @definition_A_4_3 -- 250:13-14

/-- Term n in Lean is term n+1 in the reciprocal sequence on p. 250. -/
def reciprocalTerm (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The real limit used both here and in Exercise A.4.3(b). -/
theorem reciprocalTermsToZero : SequenceLimit reciprocalTerm 0 := by
  apply LimitByTails.mpr
  intro ε positive
  obtain ⟨M, small⟩ := exists_nat_one_div_lt positive
  refine ⟨M, ?_⟩
  intro n later
  rw [Real.dist_eq, sub_zero, abs_of_pos (show 0 < reciprocalTerm n by unfold reciprocalTerm; positivity)]
  have denominator : 0 < (M : ℝ) + 1 := by positivity
  exact lt_of_le_of_lt (one_div_le_one_div_of_le denominator
    (add_le_add_left (Nat.cast_le.mpr later) 1)) small

/-- The example following Proposition A.4.4. The reciprocals
are Cauchy because they converge to zero in the real line.
The restricted distance is unchanged, but zero is excluded. -/
theorem p250_l46 :
    (∀ n, reciprocalTerm n ∈ Set.Ioc (0 : ℝ) 1) ∧
    CauchySeq reciprocalTerm ∧
    (¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1, SequenceLimit reciprocalTerm p) ∧
    ¬ CompleteSpace (Set.Ioc (0 : ℝ) 1) := by
  have bounds (n : ℕ) : reciprocalTerm n ∈ Set.Ioc (0 : ℝ) 1 := by
    have denominator : 0 < (n : ℝ) + 1 := by positivity
    refine ⟨one_div_pos.mpr denominator, (div_le_iff₀ denominator).mpr ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have toZero := reciprocalTermsToZero
  have cauchy := ConvergenceGivesCauchy toZero
  have missing : ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1, SequenceLimit reciprocalTerm p := by
    rintro ⟨p, member, converges⟩
    exact member.1.ne (UniqueMetricLimit toZero converges)
  refine ⟨bounds, cauchy, missing, ?_⟩
  intro complete
  let terms (n : ℕ) : Set.Ioc (0 : ℝ) 1 := ⟨reciprocalTerm n, bounds n⟩
  -- Each tail inequality uses the same distances before and after restriction.
  have realTails := CauchyTailTest.mp cauchy
  have restricted : CauchySeq terms := CauchyTailTest.mpr realTails
  obtain ⟨p, converges⟩ := CompletenessBySequences.mp complete terms restricted
  have intervalTails := LimitByTails.mp converges
  exact missing ⟨p.val, p.property, LimitByTails.mpr intervalTails⟩
abbrev ReciprocalsLoseLimit := @p250_l46 -- 250:46-51

/-- Proposition A.4.5, supplied proof for Exercise A.4.1.
View a Cauchy sequence of the subspace as a sequence in X.
Closedness keeps the ambient limit in the subspace, where
the same distances give convergence. -/
theorem proposition_A_4_5 {S : Set X} [CompleteSpace X] (closed : IsClosed S) :
    CompleteSpace S := by
  apply CompletenessBySequences.mpr
  intro u cauchy
  let points (n : ℕ) : X := (u n).val
  have tails := CauchyTailTest.mp cauchy
  have inSpace : CauchySeq points := CauchyTailTest.mpr tails
  obtain ⟨p, converges⟩ :=
    CompletenessBySequences.mp (inferInstance : CompleteSpace X) points inSpace
  have member : p ∈ S :=
    NoLimitOutsideClosedSet closed (fun n => (u n).property) converges
  have close := LimitByTails.mp converges
  exact ⟨⟨p, member⟩, LimitByTails.mpr close⟩
abbrev CompletenessOfClosedSubspace := @proposition_A_4_5 -- 250:52-53

abbrev exercise_A_4_1 := @proposition_A_4_5
abbrev InheritCompleteness := @exercise_A_4_1 -- 250:54-55

/-- Example A.4.6. The cited Corollary B.1.8 is left as
Exercise B.1.10. For a segment, take pointwise real limits
and pass the uniform Cauchy bound to the limit. Use the
three estimates of Theorem B.1.7 for continuity. -/
theorem example_A_4_6 (a b : ℝ) : CompleteSpace (IntervalFunctions a b) := by
  apply CompletenessBySequences.mpr
  intro u cauchy
  have atPoint (x : Set.Icc a b) (n k : ℕ) :
      dist (u n x) (u k x) ≤ dist (u n) (u k) := by
    rw [Real.dist_eq]
    exact (BoundedAbsoluteDifference (u n) (u k)).2 x
  have pointwise (x : Set.Icc a b) : CauchySeq (fun n => u n x) := by
    apply CauchyTailTest.mpr
    intro ε positive
    obtain ⟨M, close⟩ := CauchyTailTest.mp cauchy ε positive
    exact ⟨M, fun n later k further =>
      (atPoint x n k).trans_lt (close n later k further)⟩
  choose f limits using fun x =>
    CompletenessBySequences.mp (inferInstance : CompleteSpace ℝ) _ (pointwise x)
  have uniform (ε : ℝ) (positive : 0 < ε) :
      ∃ M, ∀ n ≥ M, ∀ x, dist (f x) (u n x) < ε := by
    obtain ⟨M, close⟩ := CauchyTailTest.mp cauchy _ (half_pos positive)
    refine ⟨M, ?_⟩
    intro n later x
    have distances : SequenceLimit (fun k => dist (u k x) (u n x)) (dist (f x) (u n x)) :=
      (limits x).dist tendsto_const_nhds
    apply lt_of_le_of_lt _ (half_lt_self positive)
    apply le_of_tendsto distances
    exact Filter.eventually_atTop.mpr ⟨M, fun k further =>
      ((atPoint x k n).trans_lt (close k further n later)).le⟩
  have continuous : Continuous f := by
    apply continuous_iff_seqContinuous.mpr
    intro points x approaching
    apply LimitByTails.mpr
    intro ε positive
    have third : 0 < ε / 3 := by positivity
    obtain ⟨k, close⟩ := uniform _ third
    have atLimit : SequenceLimit (fun n => u k (points n)) (u k x) :=
      (u k).continuous.seqContinuous approaching
    obtain ⟨N, nearby⟩ := LimitByTails.mp atLimit _ third
    refine ⟨N, ?_⟩
    intro n later
    calc
      dist (f (points n)) (f x) ≤ dist (f (points n)) (u k (points n)) +
          dist (u k (points n)) (u k x) + dist (u k x) (f x) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (u k x) (f x)]
        exact add_lt_add (add_lt_add (close k le_rfl _) (nearby n later)) (close k le_rfl x)
      _ = ε := by ring
  refine ⟨⟨f, continuous⟩, (UniformConvergenceCriterion u _).mpr ?_⟩
  rw [Metric.tendstoUniformly_iff]
  exact fun ε positive => Filter.eventually_atTop.mpr (uniform ε positive)
abbrev UniformCompleteSegment := @example_A_4_6 -- 250:56-58

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
