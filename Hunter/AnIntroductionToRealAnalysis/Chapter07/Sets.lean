import Hunter.AnIntroductionToRealAnalysis.Chapter07.Balls
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

open Set Filter Topology Metric Bornology
open scoped ENNReal

universe u
variable {X : Type u} [MetricSpace X]

theorem definition_7_23 (G : Set X) :
    IsOpen G ↔ ∀ x ∈ G, ∃ r > 0, ball x r ⊆ G := Metric.isOpen_iff

abbrev MetricOpenCriterion := @definition_7_23

theorem definition_7_24 (x : X) (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ r > 0, ball x r ⊆ U := Metric.mem_nhds_iff

abbrev MetricNeighborhoodCriterion := @definition_7_24

theorem p102_l24 (S : Set X) :
    (IsOpen S ↔ ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S) ∧
    (IsOpen S ↔ ∀ x ∈ S, S ∈ 𝓝 x) := by
  refine ⟨isOpen_iff_mem_nhds.trans ?_, isOpen_iff_mem_nhds⟩
  exact ⟨fun h x hx => ⟨S, h x hx, Subset.rfl⟩, fun h x hx => by
    obtain ⟨_, hu, hs⟩ := h x hx
    exact mem_of_superset hu hs⟩

abbrev OpenByNeighborhoods := @p102_l24

theorem definition_7_25 (F : Set X) : IsClosed F ↔ IsOpen Fᶜ := isOpen_compl_iff.symm

abbrev ClosedByComplement := @definition_7_25

def definition_7_26 (S : Set X) : Prop := ∃ x : X, ∃ r ≥ 0, ∀ y ∈ S, dist x y ≤ r

abbrev HasBoundingCenter := @definition_7_26

theorem p102_l36_counterexample :
    (∀ y ∈ ({1} : Set ℝ), dist (0 : ℝ) y ≤ 1) ∧
    ¬ ({1} : Set ℝ) ⊆ ball 0 1 := by
  simp [mem_ball, Real.dist_eq]

abbrev FixedRadiusObstruction := p102_l36_counterexample

theorem p102_l36_corrected (S : Set X) :
    definition_7_26 S ↔ ∃ x : X, ∃ r > 0, S ⊆ ball x r := by
  constructor
  · rintro ⟨x, r, hr, h⟩
    refine ⟨x, r + 1, by linarith, fun y hy => ?_⟩
    rw [mem_ball, dist_comm]
    exact (h y hy).trans_lt (lt_add_one _)
  · rintro ⟨x, r, hr, h⟩
    refine ⟨x, r, hr.le, fun y hy => ?_⟩
    rw [dist_comm]
    exact (mem_ball.mp (h hy)).le

abbrev EnlargeTheBoundingRadius := @p102_l36_corrected

theorem p102_l37 (x y : X) (r : ℝ) :
    ball x r ⊆ ball y (r + dist x y) ∧ closedBall x r ⊆ closedBall y (r + dist x y) := by
  refine ⟨ball_subset_ball' le_rfl, fun z hz => ?_⟩
  exact (dist_triangle z x y).trans (add_le_add (mem_closedBall.mp hz) le_rfl)

abbrev ShiftBoundingCenter := @p102_l37

theorem p102_l40 (S : Set X) (c : X) :
    (definition_7_26 S ↔ IsBounded S) ∧
    (definition_7_26 S ↔ ∃ r ≥ 0, ∀ y ∈ S, dist c y ≤ r) := by
  have h : definition_7_26 S ↔ ∃ r ≥ 0, ∀ y ∈ S, dist c y ≤ r := by
    constructor
    · rintro ⟨x, r, hr, hs⟩
      refine ⟨dist c x + r, add_nonneg dist_nonneg hr, fun y hy =>
        (dist_triangle c x y).trans (add_le_add le_rfl (hs y hy))⟩
    · rintro ⟨r, hr, hs⟩
      exact ⟨c, r, hr, hs⟩
  refine ⟨?_, h⟩
  rw [Metric.isBounded_iff_subset_closedBall c, h]
  constructor
  · rintro ⟨r, _, hr⟩
    exact ⟨r, fun y hy => mem_closedBall.mpr ((dist_comm y c).le.trans (hr y hy))⟩
  · rintro ⟨r, hr⟩
    refine ⟨max 0 r, le_max_left _ _, fun y hy => ?_⟩
    rw [dist_comm]
    exact (mem_closedBall.mp (hr hy)).trans (le_max_right _ _)

abbrev EveryCenterWorks := @p102_l40

theorem p102_l41 (S : Set X) :
    ediam S = ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal (dist x y) := by
  simp only [ediam, edist_dist]

abbrev ExtendedMetricDiameter := @p102_l41

theorem p102_l43_counterexample :
    let S : Set ↥(∅ : Set ℝ) := ∅
    ediam S < ∞ ∧ ¬ definition_7_26 S := by
  refine ⟨by simp, ?_⟩
  rintro ⟨x, _⟩
  exact x.property

abbrev EmptyAmbientObstruction := p102_l43_counterexample

theorem p102_l43_corrected (S : Set X) :
    (IsBounded S ↔ ediam S < ∞) ∧
    (definition_7_26 S ↔ Nonempty X ∧ ediam S < ∞) := by
  have h : IsBounded S ↔ ediam S < ∞ :=
    Metric.isBounded_iff_ediam_ne_top.trans lt_top_iff_ne_top.symm
  refine ⟨h, ?_⟩
  constructor
  · rintro ⟨x, r, hr, hs⟩
    exact ⟨⟨x⟩, h.mp ((p102_l40 S x).1.mp ⟨x, r, hr, hs⟩)⟩
  · rintro ⟨⟨x⟩, hd⟩
    exact (p102_l40 S x).1.mpr (h.mpr hd)

abbrev FiniteDiameterCriterion := @p102_l43_corrected

theorem example_7_27_counterexample : discreteBall false 1 ≠ univ :=
  example_7_22_counterexample.2

abbrev UnitDiscreteBallIsNotUniversal := example_7_27_counterexample

theorem example_7_27_corrected (A : Type*) :
    letI : MetricSpace A := installMetric (example_7_2 A)
    IsBounded (univ : Set A) ∧
    (definition_7_26 (univ : Set A) ↔ Nonempty A) ∧
    ∀ x : A, closedBall x 1 = univ ∧ ball x 2 = univ := by
  letI : MetricSpace A := installMetric (example_7_2 A)
  have le (x y : A) : dist x y ≤ 1 := by
    change discrete x y ≤ 1
    unfold discrete
    split <;> norm_num
  refine ⟨Metric.isBounded_iff.mpr ⟨1, fun x _ y _ => le x y⟩, ?_, fun x => ⟨?_, ?_⟩⟩
  · exact ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, 1, zero_le_one, fun y _ => le x y⟩⟩
  · exact eq_univ_of_forall fun y => mem_closedBall.mpr (le y x)
  · exact eq_univ_of_forall fun y => mem_ball.mpr ((le y x).trans_lt one_lt_two)

abbrev BoundedDiscreteUniverse := example_7_27_corrected

def unitFunctions (K : Type*) [TopologicalSpace K] := {f : C(K, ℝ) | ∀ x, |f x| ≤ 1}

theorem example_7_28 (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    unitFunctions K = closedBall 0 1 ∧ IsBounded (unitFunctions K) ∧
    ∀ f ∈ unitFunctions K, ‖f‖ = dist f 0 ∧ dist f 0 ≤ 1 := by
  have h : unitFunctions K = closedBall 0 1 := by
    ext f
    rw [mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_le f zero_le_one).symm
  rw [h]
  exact ⟨rfl, isBounded_closedBall, fun f hf => ⟨(dist_zero_right _).symm, hf⟩⟩

abbrev UniformlyBoundedUnitFunctions := example_7_28

theorem definition_7_29 (K : Set X) :
    IsCompact K ↔ ∀ {I : Type u} (U : I → Set X), (∀ i, IsOpen (U i)) →
      K ⊆ ⋃ i, U i → ∃ t : Finset I, K ⊆ ⋃ i ∈ t, U i :=
  isCompact_iff_finite_subcover

abbrev FiniteOpenSubcovers := @definition_7_29

theorem p103_l12 (n : ℕ) (A : Set ℝ) (B : Set (E n)) :
    (IsCompact A ↔ IsClosed A ∧ IsBounded A) ∧
    (IsCompact B ↔ IsClosed B ∧ IsBounded B) :=
  ⟨Metric.isCompact_iff_isClosed_bounded, Metric.isCompact_iff_isClosed_bounded⟩

abbrev EuclideanHeineBorel := p103_l12

theorem p103_l13 {S : Set X} (h : IsCompact S) :
    IsClosed S ∧ IsBounded S ∧ (definition_7_26 S ↔ Nonempty X) := by
  refine ⟨h.isClosed, h.isBounded, ?_⟩
  rw [(p102_l43_corrected S).2]
  exact and_iff_left ((p102_l43_corrected S).1.mp h.isBounded)

abbrev NecessaryCompactConditions := @p103_l13

theorem p103_l14 (A : Type*) [Infinite A] :
    letI : MetricSpace A := installMetric (example_7_2 A)
    IsClosed (univ : Set A) ∧ IsBounded (univ : Set A) ∧ ¬ IsCompact (univ : Set A) := by
  letI : MetricSpace A := installMetric (example_7_2 A)
  have hs (x : A) : ball x 1 = {x} :=
    (example_7_22_corrected x 1).2.1 zero_lt_one le_rfl
  letI : DiscreteTopology A := discreteTopology_iff_isOpen_singleton.mpr fun x => by
    rw [← hs]
    exact isOpen_ball
  exact ⟨isClosed_univ, (example_7_27_corrected A).1,
    fun h => Set.infinite_univ (isCompact_iff_finite.mp h)⟩

abbrev InfiniteDiscreteCounterexample := p103_l14

theorem definition_7_30 (A : Set X) (x : X) :
    x ∈ interior A ↔ ∃ r > 0, ball x r ⊆ A :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff

abbrev InteriorBallCriterion := @definition_7_30

theorem definition_7_30_4 (A : Set X) (x : X) :
    x ∈ derivedSet A ↔ ∀ r > 0, ∃ y ∈ A, y ≠ x ∧ y ∈ ball x r := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro h r hr
    obtain ⟨y, ⟨hy, ha⟩, hne⟩ := h _ (ball_mem_nhds x hr)
    exact ⟨y, ha, hne, hy⟩
  · intro h U hU
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, ha, hne, hy⟩ := h r hr
    exact ⟨y, ⟨hs hy, ha⟩, hne⟩

abbrev AccumulationBallCriterion := @definition_7_30_4

theorem definition_7_30_2 (A : Set X) (x : X) :
    (x ∈ A ∧ x ∉ derivedSet A) ↔ ∃ r > 0, ball x r ∩ A = {x} := by
  rw [definition_7_30_4]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨r, hr⟩ := not_forall.mp h
    obtain ⟨hr, hs⟩ := Classical.not_imp.mp hr
    refine ⟨r, hr, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem_ball_self hr, hx⟩)⟩
    intro y hy
    apply mem_singleton_iff.mpr
    by_contra hn
    exact hs ⟨y, hy.2, hn, hy.1⟩
  · rintro ⟨r, hr, he⟩
    have hx : x ∈ ball x r ∩ A := by rw [he]; exact mem_singleton _
    refine ⟨hx.2, fun h => ?_⟩
    obtain ⟨y, hy, hn, hb⟩ := h r hr
    exact hn (mem_singleton_iff.mp (he.subset ⟨hb, hy⟩))

abbrev IsolatedBallCriterion := @definition_7_30_2

theorem definition_7_30_3 (A : Set X) (x : X) :
    x ∈ frontier A ↔ ∀ r > 0,
      (∃ y ∈ A, dist x y < r) ∧ (∃ z ∉ A, dist x z < r) := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, Metric.mem_closure_iff,
    Metric.mem_closure_iff]
  exact ⟨fun h r hr => ⟨h.1 r hr, h.2 r hr⟩,
    fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩⟩

abbrev BoundaryBallCriterion := @definition_7_30_3

theorem p103_l26 (A : Set X) :
    (IsOpen A ↔ A ⊆ interior A) ∧ (IsClosed A ↔ derivedSet A ⊆ A) :=
  ⟨⟨fun h => h.interior_eq.symm.subset, fun h =>
    interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset h)⟩,
    isClosed_iff_derivedSet_subset A⟩

abbrev OpenAndClosedPointTests := @p103_l26

end Hunter.AnIntroductionToRealAnalysis.Chapter07
