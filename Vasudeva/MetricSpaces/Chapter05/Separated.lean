import Vasudeva.MetricSpaces.Chapter05.Nets

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Bornology Topology Chapter01 Chapter02
open scoped ENNReal
variable {X : Type*} [MetricSpace X]

theorem remark_5_1_6_discrete [Infinite X] (unit : UnitDiscrete X) :
    (∀ A : Set X, IsClosed A ∧ IsBounded A) ∧
    FailsFiniteSubcover univ (fun x : X => {x}) ∧ ¬CompactSpace X := by
  have failure : FailsFiniteSubcover univ (fun x : X => {x}) := by
    refine ⟨fun _ => example_2_1_6_iii unit _, fun x _ => mem_iUnion.mpr ⟨x, rfl⟩,
      fun indices cover => ?_⟩
    obtain ⟨x, missing⟩ := indices.exists_notMem
    exact missing (by simpa using cover (mem_univ x))
  refine ⟨fun A => ⟨isOpen_compl_iff.mp (example_2_1_6_iii unit _),
    Metric.isBounded_iff.mpr ⟨1, ?_⟩⟩, failure,
    fun compact => failure.notCompact (isCompact_univ_iff.mpr compact)⟩
  intro x _ y _
  by_cases same : x = y
  · simp [same]
  exact (unit x y same).le
abbrev InfiniteDiscreteSingletonCover := @remark_5_1_6_discrete

theorem example_5_1_9_ii [Infinite X] (unit : UnitDiscrete X) :
    (¬ ∃ A : Set X, p180_l47 (1/2) A) ∧ ¬TotallyBounded (univ : Set X) := by
  have impossible : ¬ ∃ A : Set X, p180_l47 (1/2) A := by
    rintro ⟨A, finite, _, covers⟩
    obtain ⟨x, omitted⟩ := finite.exists_notMem
    obtain ⟨y, member, near⟩ := covers x
    rw [unit x y (fun same => omitted (same.symm ▸ member))] at near
    norm_num at near
  exact ⟨impossible, fun bounded => impossible ((definition_5_1_8 X).mp bounded _ (by norm_num))⟩
abbrev NoFiniteDiscreteHalfNet := @example_5_1_9_ii

lemma spacedCover {u : ℕ → X} (apart : ∀ i j, i ≠ j → 1 ≤ dist (u i) (u j)) :
    IsClosed (range u) ∧ FailsFiniteSubcover (range u) (fun i => ball (u i) 1) := by
  constructor
  · apply Metric.isClosed_of_pairwise_le_dist one_pos
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ different
    exact apart i j (fun equal => different (congrArg u equal))
  refine ⟨fun _ => isOpen_ball, ?_, fun indices covers => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨i, mem_ball_self one_pos⟩
  obtain ⟨i, missing⟩ := indices.exists_notMem
  obtain ⟨j, selected, near⟩ := mem_iUnion₂.mp (covers (mem_range_self i))
  exact (apart i j (fun same => missing (same.symm ▸ selected))).not_gt (mem_ball.mp near)

theorem remark_5_1_6_axes :
    (∀ i j, i ≠ j → dist (axis i) (axis j) = Real.sqrt 2) ∧
    range axis ⊆ closedBall 0 2 ∧ IsBounded (range axis) ∧ IsClosed (range axis) ∧
    FailsFiniteSubcover (range axis) (fun i => ball (axis i) 1) ∧ ¬IsCompact (range axis) := by
  obtain ⟨apart, bounded, _⟩ := example_2_1_42_iv
  obtain ⟨closed, failure⟩ := spacedCover (u := axis) fun i j different => by
    rw [apart i j different]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨apart, ?_, bounded, closed, failure, failure.notCompact⟩
  rintro _ ⟨i,rfl⟩
  rw [mem_closedBall, dist_zero_right, axis, lp.norm_single (by norm_num)]
  norm_num
abbrev ClosedBoundedNoncompactAxes := remark_5_1_6_axes

theorem p180_l35 : derivedSet (range axis) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x limit
  obtain ⟨i, rfl⟩ := (isClosed_iff_derivedSet_subset _).mp remark_5_1_6_axes.2.2.2.1 limit
  obtain ⟨_, ⟨j, rfl⟩, distinct, near⟩ :=
    (definition_2_1_17 _ _).mp limit (Real.sqrt 2) (by positivity)
  exact (example_2_1_42_iv.1 j i (fun same => distinct (congrArg axis same))).not_lt near
abbrev CoordinateVectorsHaveNoLimitPoint := p180_l35

def basis (p : ℝ≥0∞) (i : ℕ) : PowerSpace ℝ p := lp.single p i 1

theorem remark_5_1_6_power (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (range (basis p)) ∧ IsBounded (range (basis p)) ∧
    ¬IsCompact (range (basis p)) := by
  have positive : 0 < p := one_pos.trans_le Fact.out
  obtain ⟨closed, failure⟩ := spacedCover (u := basis p) fun i j different => by
    rw [dist_eq_norm]
    simpa [basis, lp.coeFn_sub, Pi.single_eq_of_ne different] using
      lp.norm_apply_le_norm positive.ne' (basis p i - basis p j) i
  refine ⟨closed, (isBounded_closedBall (x := (0 : PowerSpace ℝ p)) (r := 1)).subset ?_,
    failure.notCompact⟩
  rintro _ ⟨i,rfl⟩
  simp [mem_closedBall, basis, lp.norm_single positive]
abbrev NoncompactCoordinateVectors := @remark_5_1_6_power

theorem example_5_1_9_iii :
    (¬ ∃ A : Set (PowerSpace ℝ 2), A.Finite ∧
      ∀ i, ∃ a ∈ A, dist (axis i) a < 1 / Real.sqrt 2) ∧ ¬TotallyBounded (range axis) := by
  have impossible : ¬ ∃ A : Set (PowerSpace ℝ 2), A.Finite ∧
      ∀ i, ∃ a ∈ A, dist (axis i) a < 1 / Real.sqrt 2 := by
    rintro ⟨A, finite, covers⟩
    choose center inside near using covers
    have injective : Function.Injective center := by
      intro i j same
      by_contra distinct
      have last := near j
      rw [← same, dist_comm] at last
      have twice : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
        field_simp
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [dist_triangle (axis i) (center i) (axis j), near i,
        example_2_1_42_iv.1 i j distinct]
    exact (infinite_range_of_injective injective) (finite.subset (range_subset_iff.mpr inside))
  refine ⟨impossible, fun bounded => ?_⟩
  obtain ⟨A, finite, covers⟩ := Metric.totallyBounded_iff.mp bounded
    (1 / Real.sqrt 2) (by positivity)
  refine impossible ⟨A, finite, fun i => ?_⟩
  obtain ⟨center, selected, near⟩ := mem_iUnion₂.mp (covers (mem_range_self i))
  exact ⟨center, selected, mem_ball.mp near⟩
abbrev AxisNetRequiresInfinitelyManyCenters := example_5_1_9_iii

theorem p182_l10 : ¬TotallyBounded (univ : Set (PowerSpace ℝ 2)) :=
  fun bounded => example_5_1_9_iii.2 (bounded.subset (subset_univ _))
abbrev SquareSummableSpaceNotTotallyBounded := p182_l10

theorem equation_5_1 {u : ℕ → X} {x : X} (fails : ¬Tendsto u atTop (𝓝 x)) :
    ∃ ε > 0, ∀ N, ∃ n ≥ N, 2*ε ≤ dist (u n) x := by
  rw [Metric.tendsto_atTop] at fails
  push Not at fails
  obtain ⟨δ, positive, often⟩ := fails
  exact ⟨δ/2, half_pos positive, by rwa [show 2 * (δ/2) = δ by ring]⟩
abbrev FailureOfConvergenceAtTwiceRadius := @equation_5_1

theorem p184_l21 {u : ℕ → X} {x : X} (cauchy : CauchySeq u)
    (fails : ¬Tendsto u atTop (𝓝 x)) :
    ∃ ε > 0, {n | u n ∈ ball x ε}.Finite := by
  obtain ⟨ε, positive, often⟩ := equation_5_1 fails
  obtain ⟨N, close⟩ := Metric.cauchySeq_iff.mp cauchy ε positive
  obtain ⟨k, late, far⟩ := often N
  refine ⟨ε, positive, (finite_lt_nat N).subset fun m inside => ?_⟩
  change m < N
  by_contra! later
  have near : dist (u m) x < ε := inside
  linarith [dist_triangle (u k) (u m) x, close k late m later]
abbrev CauchySequenceAvoidsNonlimit := @p184_l21

end Vasudeva.MetricSpaces.Chapter05
