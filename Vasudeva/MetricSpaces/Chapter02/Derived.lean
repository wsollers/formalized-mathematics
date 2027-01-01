import Vasudeva.MetricSpaces.Chapter02.Balls
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Filter
open scoped Topology
variable {X : Type*} [MetricSpace X] {A B : Set X} {x : X}

theorem definition_2_1_17 (x : X) (A : Set X) :
    x ∈ derivedSet A ↔ ∀ r > 0, ∃ y ∈ A, y ≠ x ∧ dist y x < r := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro frequent r positive
    obtain ⟨y, ⟨near, member⟩, distinct⟩ := frequent _ (ball_mem_nhds x positive)
    exact ⟨y, member, distinct, near⟩
  · intro frequent U neighborhood
    obtain ⟨r, positive, fits⟩ := Metric.mem_nhds_iff.mp neighborhood
    obtain ⟨y, member, distinct, near⟩ := frequent r positive
    exact ⟨y, ⟨fits near, member⟩, distinct⟩
abbrev PuncturedBallCriterion := @definition_2_1_17

theorem proposition_2_1_19 (limit : x ∈ derivedSet A) {r : ℝ} (positive : 0 < r) :
    (ball x r ∩ A).Infinite := by
  apply Set.Infinite.of_accPt (x := x)
  rw [accPt_iff_nhds]
  intro U neighborhood
  obtain ⟨y, ⟨⟨near, inside⟩, member⟩, distinct⟩ :=
    accPt_iff_nhds.mp (mem_derivedSet.mp limit) _ (inter_mem neighborhood (ball_mem_nhds x positive))
  exact ⟨y, ⟨near, inside, member⟩, distinct⟩
abbrev InfinitelyManyNearbyPoints := @proposition_2_1_19

theorem proposition_2_1_20 (x : X) (A : Set X) :
    x ∈ derivedSet A ↔ ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Function.Injective u ∧
      Tendsto (fun n => dist (u n) x) atTop (𝓝 0) := by
  rw [definition_2_1_17]
  constructor
  · intro frequent
    let D := (fun y => dist y x) '' (A \ {x})
    have small (r : ℝ) (positive : 0 < r) : ∃ t ∈ D, t < r := by
      obtain ⟨y, member, distinct, near⟩ := frequent r positive
      exact ⟨_, ⟨y, ⟨member, distinct⟩, rfl⟩, near⟩
    have infimum : IsGLB D 0 := by
      constructor
      · rintro _ ⟨y, _, rfl⟩; exact dist_nonneg
      · intro r lower
        by_contra! positive
        obtain ⟨t, member, smaller⟩ := small r positive
        exact smaller.not_ge (lower member)
    have missing : 0 ∉ D := by
      rintro ⟨y, ⟨_, distinct⟩, zero⟩
      exact distinct (dist_eq_zero.mp zero)
    obtain ⟨t, member, _⟩ := small 1 one_pos
    obtain ⟨d, decreasing, _, converges, values⟩ :=
      infimum.exists_seq_strictAnti_tendsto_of_notMem missing ⟨t, member⟩
    choose u within distance using values
    refine ⟨u, fun n => (within n).1, fun i j equal => decreasing.injective ?_, ?_⟩
    · rw [← distance i, ← distance j, equal]
    · simp only [distance]; exact converges
  · rintro ⟨u, within, injective, converges⟩ r positive
    obtain ⟨n, tail⟩ := eventually_atTop.1 (converges.eventually (gt_mem_nhds positive))
    by_cases equal : u n = x
    · exact ⟨_, within (n+1), fun other => (Nat.succ_ne_self n)
        (injective (other.trans equal.symm)), tail _ (Nat.le_succ _)⟩
    exact ⟨_, within n, equal, tail n le_rfl⟩
abbrev DistinctSequenceTest := @proposition_2_1_20

theorem example_2_1_18_i : derivedSet (range stepRadius) = {0} := by
  ext x
  constructor
  · intro limit
    by_contra unequal
    have positive := dist_pos.mpr (show x ≠ 0 from unequal)
    obtain ⟨N, tail⟩ := Metric.tendsto_atTop.mp radiusLimit _ (half_pos positive)
    apply proposition_2_1_19 limit (half_pos positive)
    refine ((finite_Iio N).image stepRadius).subset ?_
    rintro _ ⟨near, n, rfl⟩
    refine ⟨n, ?_, rfl⟩
    change n < N
    by_contra! late
    have left := mem_ball.mp near
    rw [dist_comm] at left
    linarith [tail n late, dist_triangle x (stepRadius n) 0]
  · rintro rfl
    rw [definition_2_1_17]
    intro r positive
    obtain ⟨n, small⟩ := smallRadius positive
    exact ⟨_, mem_range_self n, (radiusPositive n).ne',
      by simpa [Real.dist_eq, abs_of_pos (radiusPositive n)] using small⟩
abbrev ReciprocalAccumulation := example_2_1_18_i

theorem example_2_1_18_ii : derivedSet (range ((↑) : ℤ → ℝ)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x limit
  obtain ⟨n, rfl⟩ := (isClosed_iff_derivedSet_subset _).mp Real.isClosed_range_intCast limit
  obtain ⟨_, ⟨m, rfl⟩, unequal, near⟩ := (definition_2_1_17 _ _).mp limit 1 one_pos
  rw [Real.dist_eq, abs_lt] at near
  have bounds : n - 1 < m ∧ m < n + 1 := by
    have bounds : (n : ℝ) - 1 < m ∧ (m : ℝ) < n + 1 :=
      ⟨by linarith [near.1], by linarith [near.2]⟩
    exact_mod_cast bounds
  exact unequal (by rw [show m = n by omega])
abbrev IntegerAccumulation := example_2_1_18_ii

abbrev rationalPoints := range ((↑) : ℚ → ℝ)

theorem example_2_1_18_iii : derivedSet rationalPoints = univ := by
  refine eq_univ_of_forall fun x => (definition_2_1_17 _ _).mpr fun r positive => ?_
  obtain ⟨q, above, below⟩ := exists_rat_btwn (show x < x+r by linarith)
  exact ⟨q, mem_range_self q, above.ne', by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
abbrev RationalAccumulation := example_2_1_18_iii

theorem example_2_1_18_iv (unit : UnitDiscrete X) (A : Set X) : derivedSet A = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x limit
  obtain ⟨y, _, distinct, near⟩ := (definition_2_1_17 _ _).mp limit 1 one_pos
  exact near.ne (unit y x distinct)
abbrev DiscreteAccumulation := @example_2_1_18_iv

def openQuadrant := {z : ℂ | 0 < z.re ∧ 0 < z.im}
def closedQuadrant := {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im}
lemma quadrantClosed : IsClosed closedQuadrant :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)

theorem example_2_1_18_v : derivedSet openQuadrant = closedQuadrant := by
  refine Subset.antisymm ((derivedSet_subset_closure _).trans
    (closure_minimal (fun _ member => ⟨member.1.le, member.2.le⟩) quadrantClosed)) ?_
  intro z member
  let path := fun t : ℝ => z + (t : ℂ) + t * Complex.I
  have tends : Tendsto path (𝓝 0) (𝓝 z) := by
    simpa [path] using (show Continuous path by unfold path; fun_prop).tendsto 0
  rw [definition_2_1_17]
  intro r positive
  obtain ⟨δ, small, fits⟩ := Metric.mem_nhds_iff.mp (tends (ball_mem_nhds z positive))
  have realPart : (path (δ/2)).re = z.re + δ/2 := by simp [path]
  have imagPart : (path (δ/2)).im = z.im + δ/2 := by simp [path]
  refine ⟨path (δ/2), ⟨by linarith [member.1], by linarith [member.2]⟩, ?_,
    fits (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  intro equal
  rw [equal] at realPart
  linarith
abbrev QuadrantAccumulation := example_2_1_18_v

theorem example_2_1_18_vi_counterexample : derivedSet (Icc (0 : ℝ) 0) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x limit
  exact Set.Infinite.of_accPt (mem_derivedSet.mp limit) (by simp)
abbrev DegenerateIntervalException := example_2_1_18_vi_counterexample

-- `distinct` added because of Errata Vasudeva-009.
theorem example_2_1_18_vi_corrected {I : Set ℝ} (interval : I.OrdConnected)
    (distinct : I.Nontrivial) : derivedSet I = closure I := by
  rw [closure_eq_self_union_derivedSet]
  exact Subset.antisymm subset_union_right (union_subset
    (preperfect_iff_subset_derivedSet.mp
      ((isPreconnected_iff_ordConnected.mpr interval).preperfect_of_nontrivial distinct)) Subset.rfl)
abbrev NontrivialIntervalAccumulation := @example_2_1_18_vi_corrected

theorem p077_l36 {a b : ℝ} (order : a < b) :
    derivedSet (Ioo a b) = Icc a b ∧ derivedSet (Ioc a b) = Icc a b ∧
    derivedSet (Ico a b) = Icc a b ∧ derivedSet (Icc a b) = Icc a b := by
  have base : derivedSet (Ioo a b) = Icc a b := by
    obtain ⟨u, left, right⟩ := exists_between order
    obtain ⟨v, middle, last⟩ := exists_between right
    exact (example_2_1_18_vi_corrected (I := Ioo a b) inferInstance
      ⟨u, ⟨left, right⟩, v, ⟨left.trans middle, last⟩, middle.ne⟩).trans (closure_Ioo order.ne)
  have squeeze {J : Set ℝ} (inner : Ioo a b ⊆ J) (outer : J ⊆ Icc a b) :
      derivedSet J = Icc a b :=
    Subset.antisymm ((derivedSet_subset_closure _).trans (closure_minimal outer isClosed_Icc))
      (base ▸ derivedSet_mono _ _ inner)
  exact ⟨base, squeeze Ioo_subset_Ioc_self Ioc_subset_Icc_self,
    squeeze Ioo_subset_Ico_self Ico_subset_Icc_self, squeeze Ioo_subset_Icc_self Subset.rfl⟩
abbrev FourEndpointConventions := @p077_l36

theorem definition_2_1_21 (A : Set X) : IsClosed A ↔ derivedSet A ⊆ A :=
  isClosed_iff_derivedSet_subset A
abbrev ClosedByAccumulation := @definition_2_1_21
theorem example_2_1_22_i : IsClosed (range ((↑) : ℤ → ℝ)) := Real.isClosed_range_intCast
abbrev IntegersClosed := example_2_1_22_i
theorem example_2_1_22_ii : ¬IsClosed (range stepRadius) := by
  rw [definition_2_1_21, example_2_1_18_i, singleton_subset_iff]
  rintro ⟨n, equality⟩
  exact (radiusPositive n).ne' equality
abbrev ReciprocalsNotClosed := example_2_1_22_ii
theorem example_2_1_22_iii : IsClosed closedQuadrant ∧ derivedSet closedQuadrant = closedQuadrant :=
  ⟨quadrantClosed, Subset.antisymm ((definition_2_1_21 _).mp quadrantClosed)
    (by conv_lhs => rw [← example_2_1_18_v]
        exact derivedSet_mono _ _ fun _ member => ⟨member.1.le, member.2.le⟩)⟩
abbrev ClosedQuadrantPerfect := example_2_1_22_iii
theorem example_2_1_22_iv (unit : UnitDiscrete X) (A : Set X) : IsClosed A :=
  isOpen_compl_iff.mp (example_2_1_6_iii unit Aᶜ)
abbrev AllDiscreteSetsClosed := @example_2_1_22_iv
theorem proposition_2_1_23 (A : Set X) : IsClosed (derivedSet A) := isClosed_derivedSet A
abbrev DerivedSetClosed := @proposition_2_1_23
theorem theorem_2_1_24_i (inclusion : A ⊆ B) : derivedSet A ⊆ derivedSet B :=
  derivedSet_mono _ _ inclusion
abbrev AccumulationMonotonicity := @theorem_2_1_24_i
theorem theorem_2_1_24_ii (A B : Set X) :
    derivedSet (A ∪ B) = derivedSet A ∪ derivedSet B := derivedSet_union A B
abbrev AccumulationOfUnion := @theorem_2_1_24_ii
theorem theorem_2_1_24_iii (A B : Set X) : derivedSet (A ∩ B) ⊆ derivedSet A ∩ derivedSet B :=
  subset_inter (derivedSet_mono _ _ inter_subset_left) (derivedSet_mono _ _ inter_subset_right)
abbrev AccumulationIntersectionBound := @theorem_2_1_24_iii

theorem definition_2_1_25 (A : Set X) : closure A = A ∪ derivedSet A :=
  closure_eq_self_union_derivedSet A
abbrev ClosureByAccumulation := @definition_2_1_25
theorem corollary_2_1_26 (A : Set X) : IsClosed (closure A) := isClosed_closure
abbrev ClosureClosed := @corollary_2_1_26
theorem corollary_2_1_27_i (A : Set X) : IsClosed A ↔ A = closure A :=
  ⟨fun closed => closed.closure_eq.symm, fun equality => equality.symm ▸ isClosed_closure⟩
abbrev ClosureFixedPoints := @corollary_2_1_27_i
theorem corollary_2_1_27_ii (inclusion : A ⊆ B) : closure A ⊆ closure B := closure_mono inclusion
abbrev ClosureMonotonicity := @corollary_2_1_27_ii
theorem corollary_2_1_27_iii (inclusion : A ⊆ B) (closed : IsClosed B) :
    closure A ⊆ B := closure_minimal inclusion closed
abbrev LeastClosedSuperset := @corollary_2_1_27_iii

theorem proposition_2_1_28 (x : X) (A : Set X) :
    (x ∈ closure A ↔ ∀ r > 0, (ball x r ∩ A).Nonempty) ∧
    (x ∈ closure A ↔ ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)) := by
  refine ⟨?_, mem_closure_iff_seq_limit⟩
  rw [Metric.mem_closure_iff]
  exact forall_congr' fun r => forall_congr' fun _ => by
    simp only [Set.Nonempty, mem_inter_iff, mem_ball, dist_comm x, and_comm]
abbrev BallAndSequenceClosureTests := @proposition_2_1_28

theorem p080_l08 {Y : Type*} [MetricSpace Y] (embedding : X → Y) :
    closure (range embedding) = univ ↔
      ∀ y, ∃ u : ℕ → X, Tendsto (embedding ∘ u) atTop (𝓝 y) := by
  rw [eq_univ_iff_forall]
  refine forall_congr' fun y => ?_
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨v, within, converges⟩
    choose u values using within
    exact ⟨u, by simpa only [Function.comp_def, values] using converges⟩
  · rintro ⟨u, converges⟩
    exact ⟨_, fun n => mem_range_self (u n), converges⟩
abbrev SequentialDensityOfEmbedding := @p080_l08

theorem proposition_2_1_29_i (A B : Set X) : closure (A ∪ B) = closure A ∪ closure B := closure_union
abbrev ClosureOfUnion := @proposition_2_1_29_i
theorem proposition_2_1_29_ii (A B : Set X) : closure (A ∩ B) ⊆ closure A ∩ closure B :=
  subset_inter (closure_mono inter_subset_left) (closure_mono inter_subset_right)
abbrev ClosureIntersectionBound := @proposition_2_1_29_ii

theorem remark_2_1_30_i {ι : Type*} (A : ι → Set X) :
    (⋃ i, closure (A i)) ⊆ closure (⋃ i, A i) :=
  iUnion_subset fun i => closure_mono (subset_iUnion A i)
abbrev ArbitraryClosureUnionBound := @remark_2_1_30_i

lemma rationalsDense : closure rationalPoints = univ :=
  eq_univ_of_forall fun x => derivedSet_subset_closure _ (by rw [example_2_1_18_iii]; trivial)

theorem p080_l32 (enumeration : ℕ → ℚ) (onto : Function.Surjective enumeration) :
    (⋃ n, closure ({(enumeration n : ℝ)} : Set ℝ)) = rationalPoints ∧
    closure (⋃ n, ({(enumeration n : ℝ)} : Set ℝ)) = univ ∧ rationalPoints ≠ univ := by
  have union : (⋃ n, ({(enumeration n : ℝ)} : Set ℝ)) = rationalPoints := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩; exact mem_range_self _
    · rintro ⟨q, rfl⟩
      obtain ⟨n, rfl⟩ := onto q
      exact ⟨n, rfl⟩
  refine ⟨by simpa only [closure_singleton] using union, by rw [union, rationalsDense], ?_⟩
  intro equality
  exact irrational_sqrt_two (show Real.sqrt 2 ∈ rationalPoints by rw [equality]; trivial)
abbrev RationalSingletonUnion := p080_l32

theorem remark_2_1_30_ii : closure (rationalPoints ∩ rationalPointsᶜ) = ∅ ∧
    closure rationalPoints = univ ∧ closure rationalPointsᶜ = univ :=
  ⟨by simp, rationalsDense, dense_irrational.closure_eq⟩
abbrev DisjointDenseSets := remark_2_1_30_ii

theorem proposition_2_1_31 (X : Type*) [MetricSpace X] :
    IsClosed (∅ : Set X) ∧ IsClosed (univ : Set X) := ⟨isClosed_empty, isClosed_univ⟩
abbrev TrivialClosedSets := @proposition_2_1_31
theorem theorem_2_1_32 (A : Set X) : IsClosed A ↔ IsOpen Aᶜ := isOpen_compl_iff.symm
abbrev OpenComplementTest := @theorem_2_1_32
theorem theorem_2_1_33 (x : X) (r : ℝ) : IsClosed (closedBall x r) := isClosed_closedBall
abbrev ClosedBallsAreClosed := @theorem_2_1_33
theorem theorem_2_1_34_i (X : Type*) [MetricSpace X] :
    IsClosed (∅ : Set X) ∧ IsClosed (univ : Set X) := proposition_2_1_31 _
abbrev ClosedExtremes := @theorem_2_1_34_i
theorem theorem_2_1_34_ii {ι : Type*} {F : ι → Set X} (closed : ∀ i, IsClosed (F i)) :
    IsClosed (⋂ i, F i) := isClosed_iInter closed
abbrev ClosedIntersections := @theorem_2_1_34_ii
theorem theorem_2_1_34_iii {ι : Type*} [Finite ι] {F : ι → Set X} (closed : ∀ i, IsClosed (F i)) :
    IsClosed (⋃ i, F i) := isClosed_iUnion_of_finite closed
abbrev FiniteClosedUnions := @theorem_2_1_34_iii

theorem remark_2_1_35 :
    (⋃ n : ℕ, closedBall (0 : ℂ) (1 - stepRadius (n+1))) = ball 0 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → z ∈ derivedSet (ball 0 1) ∧ z ∉ ball 0 1) ∧
    ¬IsClosed (ball (0 : ℂ) 1) := by
  have boundary (z : ℂ) (unit : ‖z‖ = 1) : z ∈ derivedSet (ball 0 1) ∧ z ∉ ball 0 1 := by
    have outside : z ∉ ball 0 1 := by simp [mem_ball, unit]
    have near : z ∈ closure (ball 0 1) := by rw [closure_ball _ one_ne_zero]; simp [unit]
    rw [definition_2_1_25] at near
    exact ⟨near.resolve_left outside, outside⟩
  refine ⟨?_, boundary, fun closed => (boundary 1 norm_one).2
    ((definition_2_1_21 _).mp closed (boundary 1 norm_one).1)⟩
  ext z
  simp only [mem_iUnion, mem_closedBall, mem_ball]
  constructor
  · rintro ⟨n, bound⟩; linarith [radiusPositive (n+1)]
  · intro near
    obtain ⟨N, tail⟩ := eventually_atTop.mp (radiusLimit.eventually (gt_mem_nhds (sub_pos.mpr near)))
    exact ⟨N, by linarith [tail _ (Nat.le_succ N)]⟩
abbrev ExpandingClosedDisks := remark_2_1_35

end Vasudeva.MetricSpaces.Chapter02
