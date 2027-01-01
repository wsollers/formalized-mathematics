import OSearcoid.MetricSpaces.Chapter07.Ray
import OSearcoid.MetricSpaces.Chapter06.Completion
import Mathlib.Data.Fintype.Pigeonhole

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Filter Metric Bornology Chapter01 Chapter02 Chapter06
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S : Set X}

theorem theorem_7_8_1 {family : Set (Set X)} (finite : family.Finite)
    (balls : ∀ D ∈ family, ∃ c r, 0 < r ∧ (D = ball c r ∨ D = closedBall c r))
    (cover : S ⊆ ⋃₀ family) : IsBounded S := by
  refine (exercise_7_1 finite ?_).subset cover
  intro D member
  obtain ⟨_, _, _, rfl | rfl⟩ := balls D member
  · exact isBounded_ball
  exact isBounded_closedBall
abbrev FiniteBallCoversImplyBoundedness := @theorem_7_8_1

abbrev definition_7_8_3 (S : Set X) := TotallyBounded S
abbrev TotallyBoundedSubset := @definition_7_8_3
abbrev definition_7_8_3_space (X : Type*) [MetricSpace X] := TotallyBounded (univ : Set X)
abbrev TotallyBoundedSpace := @definition_7_8_3_space

theorem theorem_7_8_2_ii : TotallyBounded S ↔
    ∀ r > 0, ∃ centers : Set X, centers.Finite ∧ S ⊆ ⋃ c ∈ centers, ball c r :=
  Metric.totallyBounded_iff
abbrev AmbientOpenBallCriterion := @theorem_7_8_2_ii

theorem p132_l25 : TotallyBounded S ↔
    ∀ r > 0, ∃ centers : Set X, centers.Finite ∧ S ⊆ ⋃ c ∈ centers, closedBall c r := by
  rw [theorem_7_8_2_ii]
  constructor
  · intro covers r positive
    obtain ⟨centers, finite, cover⟩ := covers r positive
    exact ⟨centers, finite, cover.trans (iUnion₂_mono fun _ _ => ball_subset_closedBall)⟩
  intro covers r positive
  obtain ⟨centers, finite, cover⟩ := covers _ (half_pos positive)
  exact ⟨centers, finite, cover.trans
    (iUnion₂_mono fun _ _ => closedBall_subset_ball (half_lt_self positive))⟩
abbrev ClosedBallsGiveTheSameTotalBoundednessTest := @p132_l25

theorem theorem_7_8_2_i : TotallyBounded S ↔
    ∀ r > 0, ∃ centers : Set S, centers.Finite ∧ (univ : Set S) ⊆ ⋃ c ∈ centers, ball c r := by
  rw [← Metric.totallyBounded_iff, ← totallyBounded_image_iff isometry_subtype_coe.isUniformInducing]
  simp
abbrev InternalFiniteBallCriterion := @theorem_7_8_2_i

theorem example_7_8_4 {x : ℕ → X} (covered : TotallyBounded (range x)) :
    ∃ selection : ℕ → ℕ, StrictMono selection ∧ CauchySeq (x ∘ selection) := by
  let copy : X → UniformSpace.Completion X := (↑)
  have isometry : Isometry copy := UniformSpace.Completion.coe_isometry
  have compact := (covered.image isometry.uniformContinuous).closure.isCompact_of_isClosed
    isClosed_closure
  obtain ⟨_, _, selection, increasing, limit⟩ := compact.tendsto_subseq (x := copy ∘ x)
    (fun n => subset_closure (mem_image_of_mem copy (mem_range_self n)))
  refine ⟨selection, increasing, ?_⟩
  have cauchy := limit.cauchySeq
  simpa only [Metric.cauchySeq_iff, Function.comp_apply, isometry.dist_eq] using cauchy
abbrev TotallyBoundedRangeYieldsACauchySubsequence := @example_7_8_4

theorem p132_l09 (failure : ¬ TotallyBounded S) :
    ∃ r > 0, ∃ x : ℕ → X, (∀ n, x n ∈ S) ∧ ∀ i j, i < j → r < dist (x j) (x i) := by
  rw [p132_l25] at failure
  obtain ⟨r, failure⟩ := not_forall.mp failure
  obtain ⟨positive, misses⟩ := _root_.not_imp.mp failure
  have extension (A : Set X) (finite : A.Finite) : ∃ x ∈ S, ∀ y ∈ A, r < dist x y := by
    obtain ⟨x, member, outside⟩ := not_subset.mp (show ¬ S ⊆ ⋃ c ∈ A, closedBall c r
      from fun cover => misses ⟨A, finite, cover⟩)
    exact ⟨x, member, fun y hy => lt_of_not_ge fun near =>
      outside (mem_iUnion₂.mpr ⟨y, hy, mem_closedBall.mpr near⟩)⟩
  obtain ⟨x, construction⟩ := seq_of_forall_finite_exists
    (P := fun x A => x ∈ S ∧ ∀ y ∈ A, r < dist x y) extension
  exact ⟨r, positive, x, fun n => (construction n).1, fun i j less =>
    (construction j).2 _ (mem_image_of_mem x (mem_Iio.mpr less))⟩
abbrev FailureOfTotalBoundednessGivesASeparatedSequence := @p132_l09

theorem p132_l11_counterexample : ∃ S : Set ℝ,
    (∀ centers : Set ℝ, centers.Finite → ¬ S ⊆ ⋃ c ∈ centers, closedBall c 1) ∧
      ∃ F ⊆ S, F.Finite ∧ ∃ z, (∀ y ∈ F, 1 < dist z y) ∧ ¬ insert z F ⊆ S := by
  refine ⟨Ici 0, fun centers finite cover => ?_, {0}, by simp, finite_singleton 0, -2, ?_, ?_⟩
  · have bounded : IsBounded (⋃ c ∈ centers, closedBall c (1 : ℝ)) :=
      (isBounded_biUnion finite).mpr fun _ _ => isBounded_closedBall
    exact not_bddAbove_Ici (0 : ℝ) (bounded.subset cover).bddAbove
  · norm_num [Real.dist_eq]
  · norm_num [insert_subset_iff]
abbrev ExteriorPointLeavesTheRelationDomain := p132_l11_counterexample

-- `z ∈ S`: added because of Errata OSearcoid-059.
theorem p132_l11_corrected {r : ℝ}
    (failure : ∀ centers : Set X, centers ⊆ S → centers.Finite →
      ¬ S ⊆ ⋃ c ∈ centers, closedBall c r)
    {F : Set X} (inside : F ⊆ S) (finite : F.Finite) :
    ∃ z ∈ S, (∀ y ∈ F, r < dist z y) ∧ insert z F ⊆ S ∧ (insert z F).Finite := by
  obtain ⟨z, member, outside⟩ := not_subset.mp (failure F inside finite)
  exact ⟨z, member, fun y near => lt_of_not_ge fun close =>
    outside (mem_iUnion₂.mpr ⟨y, near, mem_closedBall.mpr close⟩),
    insert_subset member inside, finite.insert z⟩
abbrev InteriorExtensionsStayInTheRelationDomain := @p132_l11_corrected

theorem noCauchySelection {x : ℕ → X} {r : ℝ} (positive : 0 < r)
    (separated : ∀ i j, i < j → r ≤ dist (x j) (x i)) {selection : ℕ → ℕ}
    (increasing : StrictMono selection) : ¬ CauchySeq (x ∘ selection) := by
  intro cauchy
  obtain ⟨k, close⟩ := Metric.cauchySeq_iff'.mp cauchy r positive
  exact (close (k+1) k.le_succ).not_ge (separated _ _ (increasing k.lt_succ_self))

theorem theorem_7_8_2_iii : TotallyBounded S ↔
    ∀ x : ℕ → X, (∀ n, x n ∈ S) →
      ∃ selection : ℕ → ℕ, StrictMono selection ∧ CauchySeq (x ∘ selection) := by
  refine ⟨fun total x inside => example_7_8_4 (total.subset (range_subset_iff.mpr inside)), ?_⟩
  intro extract
  by_contra failure
  obtain ⟨r, positive, x, inside, separated⟩ := p132_l09 failure
  obtain ⟨_, increasing, cauchy⟩ := extract x inside
  exact noCauchySelection positive (fun i j less => (separated i j less).le) increasing cauchy
abbrev TotalBoundednessByCauchySubsequenceExtraction := @theorem_7_8_2_iii

theorem p131_l34 {family : Set (Set X)} (finite : family.Finite) (x : ℕ → X)
    (cover : range x ⊆ ⋃₀ family) : ∃ A ∈ family, {n | x n ∈ A}.Infinite := by
  classical
  have choices (n) : ∃ A : family, x n ∈ A.val := by
    obtain ⟨A, member, inside⟩ := mem_sUnion.mp (cover (mem_range_self n))
    exact ⟨⟨A, member⟩, inside⟩
  choose chooseSet inside using choices
  letI := finite.to_subtype
  obtain ⟨A, often⟩ := _root_.Finite.exists_infinite_fiber chooseSet
  exact ⟨A.val, A.property, (infinite_coe_iff.mp often).mono fun n equal => by
    change chooseSet n = A at equal
    rw [← equal]
    exact inside n⟩
abbrev OneMemberOfAFiniteCoverReceivesInfinitelyManyIndices := @p131_l34

theorem p131_l27_counterexample :
    (univ : Set ℕ).Infinite ∧ TotallyBounded (range fun _ : ℕ => (0 : ℝ)) ∧
      ¬ 0 < diam (range fun _ : ℕ => (0 : ℝ)) / 4 := by
  simp [infinite_univ, totallyBounded_singleton]
abbrev ConstantSequenceGivesZeroQuarterDiameter := p131_l27_counterexample

-- `≤` half the diameter, so that zero diameter is covered, because of Errata OSearcoid-016.
theorem p131_l42 {x : ℕ → X} (total : TotallyBounded (range x))
    {J : Set ℕ} (infinite : J.Infinite) :
    ∃ K ⊆ J, K.Infinite ∧ diam (x '' K) ≤ diam (x '' J) / 2 := by
  rcases eq_or_lt_of_le (diam_nonneg (s := x '' J)) with zero | positive
  · exact ⟨J, Subset.rfl, infinite, by rw [← zero, zero_div]⟩
  obtain ⟨indices, increasing, inside⟩ :=
    extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr infinite)
  obtain ⟨selection, strict, cauchy⟩ := theorem_7_8_2_iii.mp total (x ∘ indices)
    (fun n => mem_range_self _)
  obtain ⟨k, close⟩ := Metric.cauchySeq_iff.mp cauchy _ (half_pos positive)
  let tail (n : ℕ) := indices (selection (n + k))
  have increasingTail : StrictMono tail := increasing.comp (strict.comp
    (show StrictMono (fun n : ℕ => n + k) from fun _ _ less => Nat.add_lt_add_right less k))
  refine ⟨range tail, range_subset_iff.mpr (fun _ => inside _),
    infinite_range_of_injective increasingTail.injective,
    diam_le_of_forall_dist_le (half_pos positive).le ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ _ ⟨_, ⟨m, rfl⟩, rfl⟩
  exact (close (n+k) (Nat.le_add_left _ _) (m+k) (Nat.le_add_left _ _)).le
abbrev EveryInfiniteIndexSetHasAnInfiniteHalfDiameterRefinement := @p131_l42

theorem p132_l37 [IsEmpty X] : TotallyBounded (univ : Set X) := by
  rw [Set.eq_empty_of_isEmpty (univ : Set X)]
  exact totallyBounded_empty
abbrev EmptyCarrierIsTotallyBounded := @p132_l37

theorem example_7_8_4_failure : TotallyBounded (range intervalReciprocal) ∧
    ¬ ∃ z, subsequenceLimit intervalReciprocal z :=
  ⟨example_6_8_5.1.totallyBounded_range, exercise_6_10.1⟩
abbrev HalfOpenReciprocalRangeLacksASubsequenceLimit := example_7_8_4_failure

theorem theorem_7_8_5 {A : Set ℝ} (bound : IsBounded A) : TotallyBounded A :=
  bound.isCompact_closure.totallyBounded.subset subset_closure
abbrev BoundedRealSetsAreTotallyBounded := @theorem_7_8_5

theorem p133_l14 {a b r : ℝ} {n : ℕ} (positive : 0 < r) (length : (b-a)/r < n) :
    Icc a b ⊆ ⋃ k ∈ Icc 1 n, closedBall (a + (k : ℝ)*r) r := by
  intro x member
  let k := ⌊(x-a)/r⌋₊
  have nonnegative := div_nonneg (sub_nonneg.mpr member.1) positive.le
  have lower : (k : ℝ) ≤ (x-a)/r := Nat.floor_le nonnegative
  have upper : (x-a)/r < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have before : (k : ℝ) < n := lower.trans_lt
    ((div_le_div_of_nonneg_right (sub_le_sub member.2 le_rfl) positive.le).trans_lt length)
  have index : k < n := by exact_mod_cast before
  refine mem_iUnion₂.mpr ⟨k+1, ⟨Nat.succ_pos _, index⟩, ?_⟩
  rw [mem_closedBall, Real.dist_eq, abs_le]
  push_cast
  constructor <;> linarith [(le_div_iff₀ positive).mp lower, (div_lt_iff₀ positive).mp upper]
abbrev EquallySpacedClosedBallsCoverAFiniteInterval := @p133_l14

theorem example_7_8_6 {T : Type*} (A : Set T) (infinite : A.Infinite) :
    letI := (example_1_1_7 T).toSpace
    IsBounded A ∧ ¬ TotallyBounded A := by
  classical
  letI := (example_1_1_7 T).toSpace
  refine ⟨Metric.isBounded_iff.mpr ⟨1, ?_⟩, fun total => ?_⟩
  · intro x _ y _
    change Chapter01.discrete x y ≤ 1
    unfold Chapter01.discrete
    split <;> norm_num
  obtain ⟨centers, finite, cover⟩ := Metric.totallyBounded_iff.mp total 1 zero_lt_one
  apply infinite
  apply finite.subset
  intro x member
  obtain ⟨y, hy, near⟩ := mem_iUnion₂.mp (cover member)
  have small : Chapter01.discrete x y < 1 := mem_ball.mp near
  by_cases same : x = y
  · exact same.symm ▸ hy
  simp [Chapter01.discrete, same] at small
abbrev InfiniteDiscreteSetsAreBoundedButNotTotallyBounded := @example_7_8_6

theorem theorem_7_9_1_i (total : TotallyBounded (univ : Set X))
    (A : Set X) {embedding : A → Y} (copy : Isometry embedding) :
    TotallyBounded (range embedding) := by
  have subtype : TotallyBounded (univ : Set A) := by
    rw [← totallyBounded_image_iff isometry_subtype_coe.isUniformInducing]
    exact total.subset (subset_univ _)
  simpa using subtype.image copy.uniformContinuous
abbrev IsometricCopiesOfSubsetsRetainTotalBoundedness := @theorem_7_9_1_i

theorem theorem_7_9_1_ii (total : TotallyBounded (univ : Set X)) (A Z : Set X) :
    TotallyBounded (Subtype.val ⁻¹' A : Set Z) :=
  totallyBounded_preimage isometry_subtype_coe.isUniformInducing (total.subset (subset_univ A))
abbrev RelativeTracesRetainTotalBoundedness := @theorem_7_9_1_ii

theorem theorem_7_9_2 {family : Set (Set X)} (finite : family.Finite)
    (total : ∀ A ∈ family, TotallyBounded A) : TotallyBounded (⋃₀ family) :=
  (totallyBounded_sUnion finite).mpr total
abbrev FiniteUnionsPreserveTotalBoundedness := @theorem_7_9_2

theorem exercise_7_17 (total : TotallyBounded S) : TotallyBounded (closure S) := total.closure
abbrev ClosurePreservesTotalBoundedness := @exercise_7_17

theorem p134_l06 : TotallyBounded shortRay ∧
    ¬ (letI := singleMetric.toSpace.toPseudoMetricSpace.toUniformSpace
       TotallyBounded (univ.pi fun _ : Unit => shortRay)) := by
  refine ⟨?_, fun total => exercise_7_2.2.2 ?_⟩
  · rw [← totallyBounded_image_iff isometry_subtype_coe.isUniformInducing]
    exact theorem_7_8_5 (isBounded_image_subtype_val.mpr p300_l67.1)
  letI := singleMetric.toSpace.toPseudoMetricSpace
  exact total.isBounded
abbrev MereProductMetricsCanDestroyTotalBoundedness := p134_l06

end OSearcoid.MetricSpaces.Chapter07
