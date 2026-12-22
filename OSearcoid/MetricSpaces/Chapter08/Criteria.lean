import OSearcoid.MetricSpaces.Chapter06.Convergence
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric Chapter01 Chapter02 Chapter04
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} {z : X}

theorem theorem_8_1_1_i : ContinuousAt f z ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, dist x z < δ → dist (f x) (f z) < ε :=
  Metric.continuousAt_iff
abbrev LocalDistanceCriterion := @theorem_8_1_1_i

theorem theorem_8_1_1_ii : ContinuousAt f z ↔
    ∀ ε > 0, ∃ δ > 0, f '' ball z δ ⊆ ball (f z) ε := by
  rw [theorem_8_1_1_i]
  constructor
  · intro controls ε positive
    obtain ⟨δ, small, bound⟩ := controls ε positive
    refine ⟨δ, small, ?_⟩
    rintro _ ⟨x, near, rfl⟩
    exact mem_ball.mpr (bound (mem_ball.mp near))
  intro images ε positive
  obtain ⟨δ, small, included⟩ := images ε positive
  exact ⟨δ, small, fun {x} near => mem_ball.mp (included (mem_image_of_mem f (mem_ball.mpr near)))⟩
abbrev CenteredBallImageCriterion := @theorem_8_1_1_ii

theorem theorem_8_1_1_iii : ContinuousAt f z ↔ ∀ y r, f z ∈ ball y r →
    ∃ x s, z ∈ ball x s ∧ f '' ball x s ⊆ ball y r := by
  constructor
  · intro localLimit y r inside
    obtain ⟨s, positive, contained⟩ := Metric.mem_nhds_iff.mp
      (localLimit.preimage_mem_nhds (isOpen_ball.mem_nhds inside))
    exact ⟨z, s, mem_ball_self positive, image_subset_iff.mpr contained⟩
  intro test
  apply theorem_8_1_1_ii.mpr
  intro ε positive
  obtain ⟨x, s, inside, mapped⟩ := test _ _ (mem_ball_self positive)
  obtain ⟨δ, small, fits⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds inside)
  exact ⟨δ, small, (image_mono fits).trans mapped⟩
abbrev OffCenterBallCriterion := @theorem_8_1_1_iii

theorem theorem_8_1_1_iv : ContinuousAt f z ↔ ∀ V : Set Y, IsOpen V → f z ∈ V →
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ f '' U ⊆ V := by
  constructor
  · intro localLimit V opened member
    obtain ⟨U, included, openU, center⟩ := _root_.mem_nhds_iff.mp
      (localLimit.preimage_mem_nhds (opened.mem_nhds member))
    exact ⟨U, openU, center, image_subset_iff.mpr included⟩
  intro test
  apply tendsto_def.mpr
  intro S neighborhood
  obtain ⟨V, inside, opened, member⟩ := _root_.mem_nhds_iff.mp neighborhood
  obtain ⟨U, openU, center, maps⟩ := test V opened member
  exact mem_of_superset (openU.mem_nhds center) (image_subset_iff.mp (maps.trans inside))
abbrev LocalOpenSetCriterion := @theorem_8_1_1_iv

theorem p144_l26 (failure : ¬ ContinuousAt f z) :
    ∃ ε > 0, ∃ a : ℕ → X, (∀ n, dist (a n) z < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (f (a n)) (f z)) ∧ Tendsto a atTop (𝓝 z) ∧
      ¬ Tendsto (f ∘ a) atTop (𝓝 (f z)) := by
  rw [theorem_8_1_1_i] at failure
  push_neg at failure
  obtain ⟨ε, positive, bad⟩ := failure
  choose a bounds using fun n : ℕ => bad (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨ε, positive, a, bounds, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (bounds n).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat), ?_⟩
  intro converges
  obtain ⟨n, small⟩ := (Metric.tendsto_nhds.mp converges ε positive).exists
  exact (bounds n).2.not_gt small
abbrev DiscontinuityGivesShrinkingInputsWithSeparatedImages := @p144_l26

theorem theorem_8_1_1_v : ContinuousAt f z ↔
    ∀ a : ℕ → X, Tendsto a atTop (𝓝 z) → Tendsto (f ∘ a) atTop (𝓝 (f z)) := by
  refine ⟨fun localLimit _ converges => localLimit.tendsto.comp converges, fun test => ?_⟩
  by_contra failure
  obtain ⟨_, _, a, _, converges, fails⟩ := p144_l26 failure
  exact fails (test a converges)
abbrev LocalSequenceCriterion := @theorem_8_1_1_v

abbrev definition_8_1_2 (f : X → Y) (z : X) := ContinuousAt f z
abbrev ContinuityAtAPoint := @definition_8_1_2

theorem p142_l27 (g : Segment → ℝ) (a : Segment) : ContinuousAt g a ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : Segment⦄, |x.val - a.val| < δ → |g x - g a| < ε := by
  simp only [Metric.continuousAt_iff, Subtype.dist_eq, Real.dist_eq]
abbrev IntervalLocalDistanceTest := p142_l27

theorem p143_l06 (g : Segment → ℝ) (a : Segment) : ContinuousAt g a ↔
    ∀ ε > 0, ∃ δ > 0, g '' (Subtype.val ⁻¹' Ioo (a.val - δ) (a.val + δ)) ⊆
      Ioo (g a - ε) (g a + ε) := by
  have interval (x r : ℝ) : Ioo (x - r) (x + r) = ball x r := by
    ext y
    rw [mem_Ioo, mem_ball, Real.dist_eq, abs_lt]
    constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith
  simp_rw [interval]
  exact theorem_8_1_1_ii
abbrev IntervalCenteredNeighborhoodTest := p143_l06

theorem p143_l10 (g : Segment → ℝ) (a : Segment) :
    ContinuousAt g a ↔ ∀ V : Set ℝ, IsOpen V → g a ∈ V →
      ∃ U : Set Segment, IsOpen U ∧ a ∈ U ∧ g '' U ⊆ V := theorem_8_1_1_iv
abbrev IntervalRelativeOpenSetTest := p143_l10

theorem theorem_8_3_1_i : Continuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V) :=
  continuous_def
abbrev OpenPreimageCriterion := @theorem_8_3_1_i

theorem theorem_8_3_1_ii : Continuous f ↔ ∀ F, IsClosed F → IsClosed (f ⁻¹' F) :=
  continuous_iff_isClosed
abbrev ClosedPreimageCriterion := @theorem_8_3_1_ii

theorem theorem_8_3_1_iii : Continuous f ↔
    ∀ y : Y, ∀ r > 0, IsOpen (f ⁻¹' ball y r) := by
  refine ⟨fun continuous _ _ _ => isOpen_ball.preimage continuous, fun test => ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply theorem_8_1_1_ii.mpr
  intro ε positive
  obtain ⟨δ, small, fits⟩ := Metric.mem_nhds_iff.mp
    ((test (f x) ε positive).mem_nhds (show x ∈ f ⁻¹' ball (f x) ε from mem_ball_self positive))
  exact ⟨δ, small, image_subset_iff.mpr fits⟩
abbrev OpenBallPreimageCriterion := @theorem_8_3_1_iii

theorem theorem_8_3_1_iv : Continuous f ↔ ∀ x, ContinuousAt f x :=
  continuous_iff_continuousAt
abbrev GlobalContinuityAtEveryPoint := @theorem_8_3_1_iv

theorem theorem_8_3_1_v : Continuous f ↔ ∀ x, ∀ a : ℕ → X,
    Tendsto a atTop (𝓝 x) → Tendsto (f ∘ a) atTop (𝓝 (f x)) := by
  simp_rw [theorem_8_3_1_iv, theorem_8_1_1_v]
abbrev GlobalSequenceCriterion := @theorem_8_3_1_v

theorem p147_l38 (continuous : Continuous f) {V : Set Y} (opened : IsOpen V) :
    f ⁻¹' V = ⋃₀ {U : Set X | IsOpen U ∧ f '' U ⊆ V} :=
  Subset.antisymm (subset_sUnion_of_mem ⟨opened.preimage continuous,
    image_preimage_subset _ _⟩) (sUnion_subset fun _ member => image_subset_iff.mp member.2)
abbrev OpenPreimageIsUnionOfAllAdmissibleOpenSets := @p147_l38

abbrev definition_8_3_2 (f : X → Y) := Continuous f
abbrev GlobalContinuity := @definition_8_3_2

theorem example_8_3_3 [DiscreteTopology X] (f : X → Y) : Continuous f :=
  continuous_of_discreteTopology
abbrev ArbitraryFunctionsOnDiscreteSpacesAreContinuous := @example_8_3_3

theorem p148_l17 (usual : countingNumbers → Y) (inverse : reciprocals → Y)
    (unitMetric : ℕ+ → Y) :
    Continuous usual ∧ Continuous inverse ∧
      (letI := (example_1_1_7 ℕ+).toSpace; Continuous unitMetric) := by
  letI := example_4_3_8_usual
  letI := example_4_3_8_inverse.1
  refine ⟨example_8_3_3 _, example_8_3_3 _, ?_⟩
  letI := (example_1_1_7 ℕ+).toSpace
  exact continuous_def.mpr fun _ _ => ((example_4_3_6 ℕ+).2.2 _).2
abbrev SequencesContinuousWithEachOfThreeIndexMetrics := @p148_l17

theorem example_8_3_4 (y : Y) : Continuous (fun _ : X => y) := continuous_const
abbrev ConstantMapsIgnoreBothMetrics := @example_8_3_4

theorem p148_l27 (y : Y) (B : Set Y) :
    (y ∈ B → (fun _ : X => y) ⁻¹' B = univ) ∧ (y ∉ B → (fun _ : X => y) ⁻¹' B = ∅) :=
  ⟨fun inside => by ext; simp [inside], fun outside => by ext; simp [outside]⟩
abbrev ConstantMapPreimageDichotomy := @p148_l27

theorem question_8_3_5 [Finite X] (f : X → Y) : Continuous f := by
  letI := example_4_3_8_finite X
  exact example_8_3_3 f
abbrev EveryFiniteDomainMapIsUniversallyMetricContinuous := @question_8_3_5

theorem p148_l31 : ∃ f : Bool → Bool, f false ≠ f true ∧
    ∀ domain target : MetricSpace Bool,
      @Continuous Bool Bool (underlyingTopology domain) (underlyingTopology target) f := by
  refine ⟨id, Bool.false_ne_true, fun domain target => ?_⟩
  exact @question_8_3_5 Bool Bool domain target inferInstance id
abbrev NonconstantUniversalMetricContinuityWitness := p148_l31

theorem p148_l32 {A B : Type*} (g : A → B)
    (universal : ∀ domain : TopologicalSpace A, ∀ target : TopologicalSpace B,
      @Continuous A B domain target g) (a b : A) : g a = g b := by
  have opened := (@continuous_def A B ⊤ ⊥ g).mp (universal ⊤ ⊥) {g a} (by trivial)
  rcases (TopologicalSpace.isOpen_top_iff _).mp opened with empty | all
  · have member : a ∈ g ⁻¹' {g a} := rfl
    rw [empty] at member
    exact (notMem_empty _ member).elim
  exact Eq.symm (show b ∈ g ⁻¹' {g a} by rw [all]; trivial)
abbrev UniversalTopologicalContinuityForcesConstancy := @p148_l32

end OSearcoid.MetricSpaces.Chapter08
