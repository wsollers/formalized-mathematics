import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Perfect

/-! §13.5, PDF 838–840, 843–844. In this section a neighborhood is itself
open. Use extended distances for diameter, so unbounded sets have diameter
`⊤`. Sequence index `0` stands for the first term throughout. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {x : X} {A : Set X}

theorem p838_l20 (x : X) (r : ℝ) :
    Metric.ball x r = {y | dist x y < r} :=
  Set.ext fun _ => Metric.mem_ball'

abbrev OpenBallByCenterDistance := @p838_l20

theorem p838_l23 (x : X) (r : ℝ) :
    Metric.closedBall x r = {y | dist x y ≤ r} :=
  Set.ext fun _ => Metric.mem_closedBall'

abbrev ClosedBallByCenterDistance := @p838_l23

theorem p838_l26 (G : Set X) :
    IsOpen G ↔ ∀ x ∈ G, ∃ r > 0, Metric.ball x r ⊆ G :=
  Metric.isOpen_iff

abbrev OpenByContainedBalls := @p838_l26

theorem p839_l04 (F : Set X) : IsClosed F ↔ IsOpen Fᶜ :=
  isOpen_compl_iff.symm

abbrev ClosedByOpenComplement := @p839_l04

theorem p839_l05 (E : Set X) :
    Metric.ediam E = sSup (Set.image2 edist E E) :=
  Metric.ediam_eq_sSup E

abbrev ExtendedDiameterByPairwiseDistances := @p839_l05

theorem p839_l08 (E : Set X) :
    Bornology.IsBounded E ↔ Metric.ediam E ≠ ⊤ :=
  Metric.isBounded_iff_ediam_ne_top

abbrev BoundedByFiniteDiameter := @p839_l08

abbrev p839_l11 (x : X) (G : Set X) : Prop := IsOpen G ∧ x ∈ G

abbrev OpenNeighborhoodOf := @p839_l11

abbrev p839_l12 (x : X) (ε : ℝ) := Metric.ball x ε

abbrev EpsilonNeighborhood := @p839_l12

theorem p839_l13 (x : X) (A : Set X) :
    x ∈ interior A ↔ ∃ G ⊆ A, OpenNeighborhoodOf x G :=
  mem_interior

abbrev InteriorPointByOpenNeighborhood := @p839_l13

abbrev p839_l14 (A : Set X) := interior A

abbrev MetricSetInterior := @p839_l14

theorem p839_l16 (x : X) (A : Set X) :
    AccPt x (𝓟 A) ↔ ∀ G, OpenNeighborhoodOf x G → (G ∩ A).Infinite := by
  constructor
  · intro hx G hG
    exact Set.Infinite.of_accPt (hx.nhds_inter (hG.1.mem_nhds hG.2))
  · intro h
    apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨G, hGU, ho, hx⟩ := mem_nhds_iff.mp hU
    by_contra hn
    apply h G ⟨ho, hx⟩
    apply (Set.finite_singleton x).subset
    intro y hy
    exact by_contradiction fun hne => hn ⟨y, ⟨hGU hy.1, hy.2⟩, hne⟩

abbrev AccumulationByInfiniteNeighborhoodIntersections := @p839_l16

abbrev p839_l18 (x : X) (A : Set X) : Prop := x ∈ A ∧ ¬ AccPt x (𝓟 A)

abbrev IsolatedIn := @p839_l18

private theorem accPt_iff_punctured_closure :
    AccPt x (𝓟 A) ↔ x ∈ closure (A \ {x}) :=
  accPt_principal_iff_clusterPt.trans mem_closure_iff_clusterPt.symm

theorem p839_l18_iff (x : X) (A : Set X) :
    IsolatedIn x A ↔ ∃ G, OpenNeighborhoodOf x G ∧ G ∩ A = {x} := by
  constructor
  · rintro ⟨hx, hn⟩
    have h : x ∉ closure (A \ {x}) := mt accPt_iff_punctured_closure.mpr hn
    refine ⟨(closure (A \ {x}))ᶜ, ⟨isClosed_closure.isOpen_compl, h⟩,
      Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨h, hx⟩)⟩
    intro y hy
    exact by_contradiction fun he => hy.1 (subset_closure ⟨hy.2, he⟩)
  · rintro ⟨G, hG, he⟩
    have hx : x ∈ G ∩ A := he.symm.subset (mem_singleton x)
    refine ⟨hx.2, fun h => ?_⟩
    have hi := (p839_l16 x A).mp h G hG
    rw [he] at hi
    exact hi (finite_singleton _)

abbrev IsolatedBySingletonIntersection := @p839_l18_iff

theorem p839_l19 (x : X) (A : Set X) :
    x ∈ closure A ↔ x ∈ A ∨ AccPt x (𝓟 A) :=
  mem_closure_iff_clusterPt.trans clusterPt_principal

abbrev ClosureByMembersAndAccumulationPoints := @p839_l19

theorem p839_l20 (x : X) (A : Set X) :
    x ∈ frontier A ↔ ∀ G, OpenNeighborhoodOf x G →
      (G ∩ A).Nonempty ∧ (G ∩ Aᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff, mem_closure_iff]
  exact ⟨fun h G hG => ⟨h.1 G hG.1 hG.2, h.2 G hG.1 hG.2⟩,
    fun h => ⟨fun G ho hx => (h G ⟨ho, hx⟩).1, fun G ho hx => (h G ⟨ho, hx⟩).2⟩⟩

abbrev BoundaryByTwoSidedNeighborhoods := @p839_l20

theorem p840_l04 (A B : Set X) :
    B ⊆ closure A ↔ ∀ x ∈ B, ∀ r > 0, (Metric.ball x r ∩ A).Nonempty := by
  constructor
  · intro h x hx r hr
    exact mem_closure_iff.mp (h hx) _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  · intro h x hx
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨y, hy, ha⟩ := h x hx r hr
    exact ⟨y, ha, Metric.mem_ball'.mp hy⟩

abbrev DenseInAnotherSetByBalls := @p840_l04

theorem p840_l06 (A : Set X) : Dense A ↔ closure A = univ :=
  dense_iff_closure_eq

abbrev MetricDensityByClosure := @p840_l06

theorem p840_l07 (A : Set X) :
    IsNowhereDense A ↔ ∀ x : X, ∀ ε > 0, ∃ y : X, ∃ δ > 0,
      Metric.ball y δ ⊆ Metric.ball x ε ∧ Metric.ball y δ ∩ A = ∅ := by
  rw [IsNowhereDense, interior_eq_empty_iff_dense_compl]
  constructor
  · intro h x ε hε
    obtain ⟨y, hy, hn⟩ := mem_closure_iff.mp (h x) _ Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    have ho : IsOpen (Metric.ball x ε ∩ (closure A)ᶜ) :=
      Metric.isOpen_ball.inter isClosed_closure.isOpen_compl
    obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp ho y ⟨hy, hn⟩
    refine ⟨y, δ, hδ, fun _ hz => (hs hz).1, eq_empty_iff_forall_notMem.mpr ?_⟩
    exact fun _ hz => (hs hz.1).2 (subset_closure hz.2)
  · intro h x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, δ, hδ, hs, he⟩ := h x ε hε
    refine ⟨y, ?_, Metric.mem_ball'.mp (hs (Metric.mem_ball_self hδ))⟩
    intro hy
    have hne := mem_closure_iff.mp hy _ Metric.isOpen_ball (Metric.mem_ball_self hδ)
    rw [he] at hne
    exact not_nonempty_empty hne

abbrev NowhereDenseByEmptySubballs := @p840_l07

theorem p840_l09 (x : X) (hA : A.Nonempty) :
    IsGLB ((dist x ·) '' A) (Metric.infDist x A) :=
  Metric.isGLB_infDist hA

abbrev PointSetDistanceIsGreatestLowerBound := @p840_l09

theorem exercise_13_5_1_a (x : X) (A : Set X) :
    AccPt x (𝓟 A) ↔ ∀ ε > 0, ((A ∩ Metric.ball x ε) \ {x}).Nonempty := by
  constructor
  · intro h ε hε
    obtain ⟨y, ⟨hy, ha⟩, hn⟩ := accPt_iff_nhds.mp h _ (Metric.ball_mem_nhds x hε)
    exact ⟨y, ⟨ha, hy⟩, hn⟩
  · intro h
    apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, ⟨ha, hy⟩, hn⟩ := h ε hε
    exact ⟨y, ⟨hs hy, ha⟩, hn⟩

abbrev AccumulationByPuncturedBalls := @exercise_13_5_1_a

theorem exercise_13_5_1_b (x : X) (A : Set X) :
    AccPt x (𝓟 A) ↔ ∃ u : ℕ → X, (∀ n, u n ∈ A ∧ u n ≠ x) ∧
      Tendsto u atTop (𝓝 x) :=
  accPt_iff_punctured_closure.trans mem_closure_iff_seq_limit

abbrev AccumulationByConvergentSequence := @exercise_13_5_1_b

/-- In (c) the printed `x ∈ closure A` must concern `x₀` itself. -/
theorem exercise_13_5_1_c_counterexample :
    ∃ (A : Set ℝ) (x x₀ : ℝ), x ∈ closure A ∧ ¬ IsolatedIn x₀ A ∧ ¬ AccPt x₀ (𝓟 A) := by
  refine ⟨{0}, 0, 1, subset_closure (mem_singleton _), fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero h.1
  · exact (Set.Infinite.of_accPt h) (finite_singleton _)

abbrev TwoDifferentPointsDoNotTestAccumulation := exercise_13_5_1_c_counterexample

theorem exercise_13_5_1_c_corrected (x : X) (A : Set X) :
    AccPt x (𝓟 A) ↔ x ∈ closure A ∧ ¬ IsolatedIn x A := by
  rw [p839_l19]
  constructor
  · exact fun h => ⟨Or.inr h, fun hi => hi.2 h⟩
  · rintro ⟨ha | h, hn⟩
    · exact by_contradiction fun h => hn ⟨ha, h⟩
    · exact h

abbrev AccumulationByNonisolatedClosureMembership := @exercise_13_5_1_c_corrected

theorem exercise_13_5_1_d (x : X) (A : Set X) :
    AccPt x (𝓟 A) ↔ x ∉ interior (Aᶜ ∪ {x}) := by
  have he : Aᶜ ∪ {x} = (A \ {x})ᶜ := by rw [sdiff_eq, compl_inter, compl_compl]
  rw [he, interior_compl, mem_compl_iff, not_not, accPt_iff_punctured_closure]

abbrev AccumulationByComplementInterior := @exercise_13_5_1_d

theorem exercise_13_5_2 (hx : x ∈ A) : IsolatedIn x A ∨ AccPt x (𝓟 A) :=
  or_iff_not_imp_left.mpr fun hn => by_contradiction fun h => hn ⟨hx, h⟩

abbrev MemberIsIsolatedOrAccumulationPoint := @exercise_13_5_2

theorem exercise_13_5_6 (u : ℕ → X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N, ∀ k ≥ N, u k ∈ Metric.ball x ε :=
  Metric.tendsto_atTop

abbrev SequenceLimitByEventualBallMembership := @exercise_13_5_6

theorem exercise_13_5_8_balls (x : X) (ε : ℝ) :
    IsOpen (Metric.ball x ε) ∧ IsClosed (Metric.closedBall x ε) :=
  ⟨Metric.isOpen_ball, Metric.isClosed_closedBall⟩

abbrev OpenAndClosedMetricBalls := @exercise_13_5_8_balls

theorem exercise_13_5_9_a (A : Set X) : IsOpen Aᶜ ↔ IsClosed A :=
  isOpen_compl_iff

abbrev OpenComplementCharacterizesClosedSets := @exercise_13_5_9_a

theorem exercise_13_5_9_b (A : Set X) :
    IsClosed A ↔ ∀ x, AccPt x (𝓟 A) → x ∈ A := by
  constructor
  · intro hc x hx
    exact hc.closure_subset ((p839_l19 x A).mpr (.inr hx))
  · intro h
    apply closure_eq_iff_isClosed.mp
    refine Subset.antisymm ?_ subset_closure
    exact fun x hx => ((p839_l19 x A).mp hx).elim id (h x)

abbrev ClosedByContainingAllAccumulationPoints := @exercise_13_5_9_b

theorem exercise_13_5_9_c (A : Set X) : IsClosed A ↔ closure A = A :=
  closure_eq_iff_isClosed.symm

abbrev ClosedByEqualityWithClosure := @exercise_13_5_9_c

theorem exercise_13_5_10_a (X : Type*) [MetricSpace X] :
    (IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X)) ∧
      (IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X)) :=
  ⟨⟨isOpen_univ, isClosed_univ⟩, isOpen_empty, isClosed_empty⟩

abbrev BothExtremalSetsAreClopen := @exercise_13_5_10_a

theorem exercise_13_5_10_b {ι : Type*} [Finite ι] (F : ι → Set X) :
    ((∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i)) ∧
      ((∀ i, IsOpen (F i)) → IsOpen (⋂ i, F i)) :=
  ⟨isClosed_iUnion_of_finite, isOpen_iInter_of_finite⟩

abbrev FiniteClosedUnionsAndOpenIntersections := @exercise_13_5_10_b

theorem exercise_13_5_10_c {ι : Type*} (F : ι → Set X) :
    ((∀ i, IsOpen (F i)) → IsOpen (⋃ i, F i)) ∧
      ((∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) :=
  ⟨isOpen_iUnion, isClosed_iInter⟩

abbrev ArbitraryOpenUnionsAndClosedIntersections := @exercise_13_5_10_c

end Bruckner.ElementaryRealAnalysis.Chapter13
