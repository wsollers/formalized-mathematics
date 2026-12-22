import OSearcoid.MetricSpaces.Chapter06.Convergence

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Filter Metric Chapter01 Chapter02 Chapter04
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S : Set X} {z : X}

theorem theorem_6_4_1 {x : ℕ → S} (ambient : Tendsto (fun n => (x n).val) atTop (𝓝 z)) :
    ((∃ w : S, Tendsto x atTop (𝓝 w)) ↔ z ∈ S) ∧
    (∀ w : S, Tendsto x atTop (𝓝 w) ↔ w.val = z) := by
  have exactLimit (w : S) : Tendsto x atTop (𝓝 w) ↔ w.val = z := by
    rw [tendsto_subtype_rng]
    exact ⟨fun relative => tendsto_nhds_unique relative ambient,
      fun equality => by rw [equality]; exact ambient⟩
  refine ⟨⟨?_, fun member => ⟨⟨z, member⟩, (exactLimit _).mpr rfl⟩⟩, exactLimit⟩
  rintro ⟨w, relative⟩
  exact (exactLimit w).mp relative ▸ w.property
abbrev RelativeLimitExistsPreciselyWhenAmbientLimitBelongs := @theorem_6_4_1

theorem theorem_6_4_2 {x : ℕ → X} {embedding : X → Y} (copy : Isometry embedding)
    (limit : Tendsto x atTop (𝓝 z)) : Tendsto (embedding ∘ x) atTop (𝓝 (embedding z)) :=
  copy.tendsto_nhds_iff.mp limit
abbrev IsometricInclusionsPreserveLimits := @theorem_6_4_2

theorem reciprocalBounds (n : ℕ) : reciprocal n ∈ Ioc (0 : ℝ) 1 := by
  unfold reciprocal
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

def intervalReciprocal (n : ℕ) : Ioc (0 : ℝ) 1 := ⟨reciprocal n, reciprocalBounds n⟩

theorem p105_l10 : ¬ ∃ w, Tendsto intervalReciprocal atTop (𝓝 w) := by
  rw [(theorem_6_4_1 (x := intervalReciprocal) example_6_1_7).1]
  simp
abbrev ReciprocalsLoseTheirLimitOnTheHalfOpenInterval := p105_l10

theorem theorem_6_6_1_iii (_inhabited : S.Nonempty) :
    z ∈ interior S ↔ ¬ ∃ x : ℕ → X, (∀ n, x n ∈ Sᶜ) ∧ Tendsto x atTop (𝓝 z) := by
  rw [← mem_closure_iff_seq_limit, closure_compl, mem_compl_iff, not_not]
abbrev InteriorExcludesConvergenceFromTheComplement := @theorem_6_6_1_iii

theorem theorem_6_6_1_ii (inhabited : S.Nonempty) :
    z ∈ interior S ↔ ∀ x : ℕ → X, Tendsto x atTop (𝓝 z) → ∃ m, SequenceTail x m ⊆ S := by
  refine ⟨fun inside x limit => tailTest.mpr
    (limit.eventually (mem_interior_iff_mem_nhds.mp inside)), ?_⟩
  intro test
  apply (theorem_6_6_1_iii inhabited).mpr
  rintro ⟨x, outside, limit⟩
  obtain ⟨n, inside⟩ := (tailTest.mp (test x limit)).exists
  exact outside n inside
abbrev InteriorCapturesATailOfEveryApproachingSequence := @theorem_6_6_1_ii

theorem p107_l22 (failure : z ∉ interior S) :
    ∃ x : ℕ → X, (∀ n, x n ∈ Sᶜ ∩ ball z (reciprocal n)) ∧ Tendsto x atTop (𝓝 z) := by
  have adjacent : z ∈ closure Sᶜ := by rwa [closure_compl]
  choose x witness using fun n => (Chapter05.theorem_5_2_1_i z Sᶜ).mp adjacent
    (reciprocal n) (reciprocalBounds n).1
  exact ⟨x, witness, theorem_6_1_4.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds example_6_1_7 (fun _ => dist_nonneg)
    (fun n => (mem_ball.mp (witness n).2).le))⟩
abbrev ReciprocalScaleWitnessesOutsideTheInterior := @p107_l22

theorem corollary_6_6_2 (_inhabited : S.Nonempty) :
    z ∈ closure S ↔ ∃ x : ℕ → X, (∀ n, x n ∈ S) ∧ Tendsto x atTop (𝓝 z) :=
  mem_closure_iff_seq_limit
abbrev ClosureBySequencesInTheSet := @corollary_6_6_2

theorem corollary_6_6_3 : IsClosed S ↔
    ∀ (x : ℕ → X) (z : X), (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 z) → z ∈ S := by
  refine ⟨fun closed _ _ inside limit => closed.mem_of_tendsto limit
    (Eventually.of_forall inside), fun test => isClosed_of_closure_subset ?_⟩
  intro z adherent
  obtain ⟨x, inside, limit⟩ := mem_closure_iff_seq_limit.mp adherent
  exact test x z inside limit
abbrev ClosedExactlyWhenAllAmbientSequenceLimitsRemainInside := @corollary_6_6_3

theorem exercise_6_13 : Dense S ↔
    ∀ z : X, ∃ x : ℕ → X, (∀ n, x n ∈ S) ∧ Tendsto x atTop (𝓝 z) :=
  forall_congr' fun _ => mem_closure_iff_seq_limit
abbrev DensityBySequentialApproximation := @exercise_6_13

section Products
variable {ι : Type*} [Fintype ι] [indices : Nonempty ι] {E : ι → Type*} [∀ i, MetricSpace (E i)]
  {space : MetricSpace (∀ i, E i)} (product : definition_4_5_2_metric (X := E) space)
  (x : ℕ → ∀ i, E i)
include product indices

theorem theorem_6_5_1_limit (w : ∀ i, E i) : convergesFor space x w ↔
    ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (w i)) := by
  have same : underlyingTopology space = (inferInstance : TopologicalSpace (∀ i, E i)) := by
    apply TopologicalSpace.ext_iff.mpr
    intro U
    exact (Set.ext_iff.mp product U).trans (boxTopology U)
  change Tendsto x atTop (@nhds _ (underlyingTopology space) w) ↔ _
  rw [same]
  exact tendsto_pi_nhds
abbrev ProductLimitsAreExactlyCoordinateLimits := @theorem_6_5_1_limit

theorem theorem_6_5_1 : (∃ w, convergesFor space x w) ↔
    ∀ i, ∃ w, Tendsto (fun n => x n i) atTop (𝓝 w) := by
  constructor
  · rintro ⟨w, limit⟩ i
    exact ⟨w i, (theorem_6_5_1_limit product x w).mp limit i⟩
  intro coordinates
  choose w limit using coordinates
  exact ⟨w, (theorem_6_5_1_limit product x w).mpr limit⟩
abbrev ExistenceOfLimitsInAnyFiniteProductMetric := @theorem_6_5_1

omit product in
theorem p106_l22 (w : ∀ i, E i) (radius : ι → ℝ)
    (tails : ∀ i, ∃ k, SequenceTail (fun n => x n i) k ⊆ ball (w i) (radius i)) :
    ∃ k, SequenceTail x k ⊆ univ.pi (fun i => ball (w i) (radius i)) := by
  apply tailTest.mpr
  have together := eventually_all.mpr fun i => tailTest.mp (tails i)
  exact together.mono fun _ inside i _ => inside i
abbrev FiniteCoordinateBallTailsShareASingleCutoff := @p106_l22

end Products

abbrev Cube := ℕ → Segment
def coordinate (x : Cube) (i : ℕ) : ℝ := (x i).val

private theorem unitBound (x y : Cube) (i : ℕ) : |coordinate x i - coordinate y i| ≤ 1 := by
  unfold coordinate
  rw [abs_le]
  constructor <;> linarith [(x i).property.1, (x i).property.2, (y i).property.1, (y i).property.2]

theorem question_6_5_2_metric : IsMetric (uniformGap coordinate) := by
  apply uniformMetric
  · exact fun _ _ same => funext fun i => Subtype.ext (congrFun same i)
  intro x y
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact unitBound x y i
abbrev SupremumMetricOnUnitIntervalSequences := question_6_5_2_metric

theorem p300_l62 (x y : Cube) (i : ℕ) :
    dist (x i) (y i) ≤ uniformGap coordinate x y := by
  change dist (coordinate x i) (coordinate y i) ≤ _
  rw [Real.dist_eq]
  apply le_ciSup _ i
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact unitBound x y j
abbrev EachProjectionGapIsControlledByTheSupremum := p300_l62

theorem exercise_6_14 {x : ℕ → Cube} {b : Cube}
    (limit : convergesFor question_6_5_2_metric.toSpace x b) (i : ℕ) :
    Tendsto (fun m => x m i) atTop (𝓝 (b i)) := by
  have uniform : ∀ r > 0, ∀ᶠ m in atTop, uniformGap coordinate (x m) b < r := by
    letI := question_6_5_2_metric.toSpace
    exact Metric.tendsto_nhds.mp limit
  exact Metric.tendsto_nhds.mpr fun r positive => (uniform r positive).mono
    fun m near => (p300_l62 (x m) b i).trans_lt near
abbrev UniformConvergenceOnTheCubeImpliesCoordinateConvergence := @exercise_6_14

def floorPoint : Segment := ⟨0, le_rfl, zero_le_one⟩
def spike (m : ℕ) : Cube := fun i => if i = m then ⟨1, zero_le_one, le_rfl⟩ else floorPoint

theorem p106_l43 (i : ℕ) :
    (∀ m, spike m i = floorPoint ↔ i ≠ m) ∧ Tendsto (fun m => spike m i) atTop (𝓝 floorPoint) := by
  have pattern (m : ℕ) : spike m i = floorPoint ↔ i ≠ m := by
    by_cases same : i = m <;> simp [spike, same, floorPoint, Subtype.ext_iff]
  exact ⟨pattern, example_6_1_5 (singletonTail.mpr ((eventually_gt_atTop i).mono
    fun m later => (pattern m).mpr later.ne))⟩
abbrev EachSpikeCoordinateIsZeroExceptOnce := p106_l43

theorem p107_l03 (m : ℕ) : uniformGap coordinate (spike m) (fun _ => floorPoint) = 1 := by
  refine le_antisymm (ciSup_le (unitBound _ _)) ?_
  have lower := p300_l62 (spike m) (fun _ => floorPoint) m
  change dist (coordinate (spike m) m) (floorPoint.val) ≤ _ at lower
  simpa [coordinate, spike, floorPoint, Real.dist_eq] using lower
abbrev MovingSpikesStayOneUnitFromZero := p107_l03

theorem question_6_5_2 : ¬ ∃ b, convergesFor question_6_5_2_metric.toSpace spike b := by
  rintro ⟨b, limit⟩
  have zero : b = fun _ => floorPoint :=
    funext fun i => tendsto_nhds_unique (exercise_6_14 limit i) (p106_l43 i).2
  subst b
  letI := question_6_5_2_metric.toSpace
  obtain ⟨m, near⟩ := (Metric.tendsto_nhds.mp limit 1 zero_lt_one).exists
  exact (p107_l03 m).ge.not_gt near
abbrev MovingSpikesHaveNoUniformLimit := question_6_5_2

end OSearcoid.MetricSpaces.Chapter06
