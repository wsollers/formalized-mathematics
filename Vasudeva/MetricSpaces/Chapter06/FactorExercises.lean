import Vasudeva.MetricSpaces.Chapter06.ProductCompactness
import Vasudeva.MetricSpaces.Chapter05.Local
import Mathlib.Topology.Connected.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set Metric Bornology Chapter05 Topology Filter

section Finite
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]

theorem exercise_6_5_5_a [∀ i, Nonempty (X i)] :
    IsBounded (univ : Set (∀ i, X i)) ↔ ∀ i, IsBounded (univ : Set (X i)) := by
  have inhabited : (univ.pi (fun i => (univ : Set (X i)))).Nonempty :=
    ⟨fun i => Classical.arbitrary (X i), fun _ _ => mem_univ _⟩
  simpa using isBounded_pi_of_nonempty inhabited
abbrev FiniteProductBoundedness := @exercise_6_5_5_a

theorem p223_l06 [Nonempty ι] (bounded : ∀ i, IsBounded (univ : Set (X i)))
    (x y : ∀ i, X i) :
    dist x y ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => diam (univ : Set (X i))) :=
  dist_pi_le_iff'.mpr fun i =>
    (dist_le_diam_of_mem (bounded i) (mem_univ (x i)) (mem_univ (y i))).trans
      (Finset.le_sup' (fun j => diam (univ : Set (X j))) (Finset.mem_univ i))
abbrev MaximumDiameterBound := @p223_l06

theorem p223_l09 {ε : ℝ} (positive : 0 < ε) (A : ∀ i, Set (X i))
    (nets : ∀ i, p180_l47 ε (A i)) : p180_l47 ε (univ.pi A) := by
  refine ⟨Set.Finite.pi fun i => (nets i).1, positive, fun x => ?_⟩
  choose y member close using fun i => (nets i).2.2 (x i)
  exact ⟨y, fun i _ => member i, (dist_pi_lt_iff positive).mpr close⟩
abbrev FiniteBoxOfNets := @p223_l09

theorem exercise_6_5_5_b [∀ i, Nonempty (X i)] :
    TotallyBounded (univ : Set (∀ i, X i)) ↔ ∀ i, TotallyBounded (univ : Set (X i)) := by
  refine ⟨boundedFactors, fun each => (definition_5_1_8 _).mpr ?_⟩
  intro ε positive
  choose A nets using fun i => (definition_5_1_8 _).mp (each i) ε positive
  exact ⟨_, p223_l09 positive A nets⟩
abbrev FiniteProductTotalBoundedness := @exercise_6_5_5_b

theorem exercise_6_5_5_c [∀ i, Nonempty (X i)] :
    CompleteSpace (∀ i, X i) ↔ ∀ i, CompleteSpace (X i) := by
  constructor
  · intro complete
    letI := complete
    exact completeFactors
  · intro complete
    letI := complete
    infer_instance
abbrev FiniteProductCompleteness := @exercise_6_5_5_c

end Finite

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem exercise_6_5_6 : ConnectedSpace (X × Y) ↔ ConnectedSpace X ∧ ConnectedSpace Y := by
  constructor
  · intro connected
    letI := connected
    obtain ⟨x,y⟩ := Classical.arbitrary (X × Y)
    exact ⟨Function.Surjective.connectedSpace (f := Prod.fst) (fun a => ⟨(a,y), rfl⟩)
        continuous_fst,
      Function.Surjective.connectedSpace (f := Prod.snd) (fun b => ⟨(x,b), rfl⟩)
        continuous_snd⟩
  · rintro ⟨left, right⟩
    letI := left
    letI := right
    infer_instance
abbrev ConnectedProductCriterion := @exercise_6_5_6

theorem p223_l23 [ConnectedSpace X] [ConnectedSpace Y] (p q : X × Y) :
    let vertical := range (fun y : Y => (p.1,y))
    let horizontal := range (fun x : X => (x,q.2))
    Nonempty (Y ≃ₜ vertical) ∧ Nonempty (X ≃ₜ horizontal) ∧
      (p.1,q.2) ∈ vertical ∩ horizontal ∧ p ∈ vertical ∧ q ∈ horizontal ∧
      IsConnected (vertical ∪ horizontal) := by
  intro vertical horizontal
  have joint : (p.1,q.2) ∈ vertical ∩ horizontal := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  refine ⟨⟨(isEmbedding_prodMkRight p.1).toHomeomorph⟩,
    ⟨(isEmbedding_prodMkLeft q.2).toHomeomorph⟩, joint, ⟨p.2, rfl⟩, ⟨q.1, rfl⟩,
    IsConnected.union ⟨_, joint⟩ ?_ ?_⟩
  · exact isConnected_range (continuous_const.prodMk continuous_id)
  · exact isConnected_range (continuous_id.prodMk continuous_const)
abbrev TwoIntersectingCoordinateSlices := @p223_l23

theorem p223_l29_counterexample :
    ConnectedSpace ℝ ∧ ∃ x y : ℕ → ℝ,
      ¬ Summable (fun n => Chapter01.geometric n * dist (x n) (y n)) := by
  refine ⟨inferInstance, fun _ => 0, fun n => 2^(n+1), ?_⟩
  have constant : (fun n => Chapter01.geometric n * dist (0 : ℝ) (2^(n+1))) =
      fun _ : ℕ => (1 : ℝ) := by
    funext n
    rw [dist_zero_left, Real.norm_of_nonneg (by positivity), Chapter01.geometric,
      ← mul_pow]
    norm_num
  rw [constant]
  intro summable
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds summable.tendsto_atTop_zero)
abbrev ConnectedFactorsWithDivergentDistances := p223_l29_counterexample

-- `bounded` added because of Errata Vasudeva-051.
theorem p223_l29_corrected {Z : ℕ → Type*} [∀ i, MetricSpace (Z i)] [∀ i, ConnectedSpace (Z i)]
    (bounded : UnitDiameters Z) :
    letI := productMetric bounded
    ConnectedSpace (∀ i, Z i) := by
  change ConnectedSpace (∀ i, Z i)
  infer_instance
abbrev ConnectedSeriesProduct := @p223_l29_corrected

theorem exercise_6_5_7 {ι : Type*} {Z : ι → Type*} [∀ i, MetricSpace (Z i)]
    [∀ i, Nonempty (Z i)] (A : ∀ i, Set (Z i)) : Dense (univ.pi A) ↔ ∀ i, Dense (A i) := by
  refine ⟨fun dense i a => ?_, fun each => dense_pi univ fun i _ => each i⟩
  obtain ⟨x, rfl⟩ := Function.surjective_eval (β := Z) i a
  exact mem_closure_pi.mp (dense x) i (mem_univ i)
abbrev ProductDensityByFactors := @exercise_6_5_7

theorem exercise_6_5_8 [Nonempty X] [Nonempty Y] :
    LocallyCompactSpace (X × Y) ↔ LocallyCompactSpace X ∧ LocallyCompactSpace Y := by
  constructor
  · intro compact
    letI := compact
    have first : IsOpenQuotientMap (Prod.fst : X × Y → X) :=
      ⟨fun x => ⟨(x, Classical.arbitrary Y), rfl⟩, continuous_fst, isOpenMap_fst⟩
    have second : IsOpenQuotientMap (Prod.snd : X × Y → Y) :=
      ⟨fun y => ⟨(Classical.arbitrary X, y), rfl⟩, continuous_snd, isOpenMap_snd⟩
    exact ⟨first.locallyCompactSpace, second.locallyCompactSpace⟩
  · rintro ⟨left, right⟩
    letI := left
    letI := right
    infer_instance
abbrev LocallyCompactProductCriterion := @exercise_6_5_8

theorem p223_l36 [LocallyCompactSpace X] [LocallyCompactSpace Y] (x : X) (y : Y) :
    ∃ r > 0, IsCompact (closure (ball x r)) ∧ IsCompact (closure (ball y r)) ∧
      closure (ball (x,y) r) = closure (ball x r) ×ˢ closure (ball y r) ∧
      IsCompact (closure (ball (x,y) r)) := by
  obtain ⟨a, first, compactX⟩ := (definition_5_4_1 X).mp inferInstance x
  obtain ⟨b, second, compactY⟩ := (definition_5_4_1 Y).mp inferInstance y
  have left : IsCompact (closure (ball x (min a b))) := compactX.of_isClosed_subset
    isClosed_closure (closure_mono (ball_subset_ball (min_le_left _ _)))
  have right : IsCompact (closure (ball y (min a b))) := compactY.of_isClosed_subset
    isClosed_closure (closure_mono (ball_subset_ball (min_le_right _ _)))
  refine ⟨min a b, lt_min first second, left, right, ?_⟩
  rw [← ball_prod_same, closure_prod_eq]
  exact ⟨rfl, left.prod right⟩
abbrev SharedCompactBallClosure := @p223_l36

variable {Z : ℕ → Type*} [∀ i, MetricSpace (Z i)] [∀ i, Nonempty (Z i)]
    (bounded : UnitDiameters Z)

theorem exercise_6_5_9_uniform (i : ℕ) :
    letI := productMetric bounded
    UniformContinuous (p208_l27 (X := Z) i) :=
  Pi.uniformContinuous_proj Z i
abbrev UniformSeriesProjection := @exercise_6_5_9_uniform

theorem exercise_6_5_9_open (i : ℕ) :
    letI := productMetric bounded
    IsOpenMap (p208_l27 (X := Z) i) :=
  isOpenMap_eval i
abbrev OpenSeriesProjection := @exercise_6_5_9_open

include bounded in
theorem exercise_6_5_10 (u : ℕ → ∀ i, Z i) :
    Chapter01.CauchyIn (equation_6_1 (X := Z)) u ↔
      ∀ i, CauchySeq (p208_l27 i ∘ u) := by
  letI := productMetric bounded
  exact Metric.cauchySeq_iff.symm.trans (proposition_6_3_4_cauchy u)
abbrev SeriesCauchyCriterion := @exercise_6_5_10

end Vasudeva.MetricSpaces.Chapter06
