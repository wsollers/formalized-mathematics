import Wilansky.TopologyForAnalysis.Chapter09.Examples
import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Wilansky.TopologyForAnalysis.Chapter07.SmallPairs
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.Metrizable.CompletelyMetrizable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology Chapter02 Chapter03 Chapter04
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

def problem_9_1_103_def (X : Type*) [PseudoMetricSpace X] :=
  ∀ S : Set X, Bornology.IsBounded S → TotallyBounded S
abbrev BoundedImpliesTotallyBounded := problem_9_1_103_def

theorem problem_9_1_103_real : BoundedImpliesTotallyBounded ℝ :=
  fun S bounded => ((Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, Metric.isBounded_closure_of_isBounded bounded⟩).totallyBounded).subset
      subset_closure
abbrev EuclideanLineHasBoundedCoverProperty := problem_9_1_103_real

theorem problem_9_1_103 :
    let ordinary := (dist : ℝ → ℝ → ℝ)
    let squeezed := fun x y => compress (ordinary x y)
    EquivalentDistances ordinary squeezed ∧
      (letI := asSpace (problem_2_3_102_a (d := ordinary) distSemimetric).1
       ¬ BoundedImpliesTotallyBounded ℝ) := by
  intro ordinary squeezed
  have law := problem_2_3_102_a (d := ordinary) distSemimetric
  refine ⟨law.2, ?_⟩
  have nonnegative (x y : ℝ) : 0 ≤ ordinary x y := dist_nonneg
  have formula (x y : ℝ) : ordinary x y = |x-y| := Real.dist_eq x y
  letI := asSpace law.1
  intro property
  have bounded : Bornology.IsBounded (univ : Set ℝ) := by
    refine Metric.isBounded_iff.mpr ⟨1, fun x _ y _ => ?_⟩
    change ordinary x y / (1 + ordinary x y) ≤ 1
    exact (div_le_iff₀ (by linarith [nonnegative x y])).mpr (by linarith)
  obtain ⟨centers, finite, cover⟩ := Metric.totallyBounded_iff.mp (property univ bounded)
    (1/2) (by norm_num)
  obtain ⟨upper, bound⟩ := finite.bddAbove
  obtain ⟨center, belongs, near⟩ := mem_iUnion₂.mp (cover (mem_univ (upper + 2)))
  change ordinary (upper+2) center / (1 + ordinary (upper+2) center) < 1/2 at near
  rw [div_lt_iff₀ (by linarith [nonnegative (upper+2) center]), formula] at near
  linarith [bound belongs, le_abs_self (upper + 2 - center)]
abbrev CompressionDestroysBoundedCoverProperty := problem_9_1_103

theorem problem_9_1_103_note_counterexample : CompleteSpace ℝ ∧ BoundedImpliesTotallyBounded ℝ ∧
    IsComplete (univ : Set ℝ) ∧ ¬ Bornology.IsBounded (univ : Set ℝ) :=
  ⟨inferInstance, problem_9_1_103_real, isClosed_univ.isComplete,
    fun bounded => Chapter07.problem_7_2_2 (problem_9_1_103_real _ bounded)⟩
abbrev CompleteLineNeedNotBeBounded := problem_9_1_103_note_counterexample

-- Compact subsets in place of complete ones because of Errata Wilansky-051.
theorem problem_9_1_103_note_corrected {M : Type*} [MetricSpace M] [CompleteSpace M]
    (property : BoundedImpliesTotallyBounded M) (S : Set M) :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S :=
  ⟨fun compact => ⟨compact.isClosed, compact.isBounded⟩,
    fun ⟨closed, bounded⟩ => isCompact_iff_totallyBounded_isComplete.mpr
      ⟨property _ bounded, closed.isComplete⟩⟩
abbrev ClosedBoundedCompactInCompleteBoundedCoverMetric := @problem_9_1_103_note_corrected

theorem problem_9_1_103_busemann_counterexample :
    letI zeroMetric := asSpace (example_2_2_2 Bool)
    letI := zeroMetric.toUniformSpace.toTopologicalSpace
    LocallyCompactSpace Bool ∧ TopologicalSpace.SeparableSpace Bool ∧
      ¬ TopologicalSpace.MetrizableSpace Bool := by
  letI zeroMetric := asSpace (example_2_2_2 Bool)
  letI := zeroMetric.toUniformSpace.toTopologicalSpace
  refine ⟨⟨fun _ U near => ⟨U, near, Subset.rfl, (toFinite U).isCompact⟩⟩,
    ⟨⟨univ, countable_univ, dense_univ⟩⟩, fun metrizable => ?_⟩
  exact problem_9_1_5_semimetric.2 isClosed_singleton
abbrev LocallyCompactSeparableSemimetricNeedNotBeMetrizable :=
  problem_9_1_103_busemann_counterexample

theorem problem_9_1_104 {I : Type*} [Countable I] {A : I → Type*}
    [∀ i, PseudoMetricSpace (A i)] [∀ i, CompleteSpace (A i)] :
    CompleteSpace (∀ i, A i) ∧ TopologicalSpace.IsCompletelyPseudoMetrizableSpace (∀ i, A i) :=
  ⟨inferInstance, inferInstance⟩
abbrev CountableProductComplete := @problem_9_1_104

theorem problem_9_1_105 {family : Set (Set X)} (base : IsFilterBase family)
    {f : X → Y} (uniform : UniformContinuous f) (small : CauchyBase base) :
    CauchyBase (problem_3_2_5_a f base) := by
  rw [problem_9_1_1_generated, imageBaseFilter]
  exact ((problem_9_1_1_generated base).mp small).map uniform
abbrev UniformMapsPreserveCauchyBases := @problem_9_1_105

theorem completeWithSection {A B : Type*} [UniformSpace A] [UniformSpace B] [CompleteSpace A]
    {project : A → B} {sectionMap : B → A} (regular : Continuous project)
    (uniform : UniformContinuous sectionMap) (splits : Function.RightInverse sectionMap project) :
    CompleteSpace B := by
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨x, limit⟩ := CompleteSpace.complete (small.map uniform)
  have result := (regular.tendsto x).mono_left limit
  refine ⟨project x, ?_⟩
  simpa only [Tendsto, map_map, show project ∘ sectionMap = id from funext splits,
    map_id] using result

theorem problem_9_1_106 [CompleteSpace X] (change : X ≃ Y) (regular : Continuous change)
    (inverse : UniformContinuous change.symm) : CompleteSpace Y :=
  completeWithSection regular inverse change.apply_symm_apply
abbrev UniformInverseTransfersCompleteness := @problem_9_1_106

theorem problem_9_1_106_uniform (change : X ≃ᵤ Y) : CompleteSpace X ↔ CompleteSpace Y :=
  change.completeSpace_iff
abbrev UniformEquivalencePreservesCompleteness := @problem_9_1_106_uniform

theorem problem_9_1_107 [CompleteSpace X] {S : Set X} (retract : Retract S) :
    CompleteSpace S := by
  obtain ⟨project, regular, fixes⟩ := retract
  exact completeWithSection regular uniformContinuous_subtype_val fixes
abbrev CompleteSpaceRetractComplete := @problem_9_1_107

theorem problem_9_1_108 : (∃ S : Set X, Retract S ∧ Nonempty (S ≃ᵢ Y)) ↔
    ∃ (project : X → Y) (sectionMap : Y → X), Continuous project ∧
      Isometry sectionMap ∧ Function.RightInverse sectionMap project := by
  constructor
  · rintro ⟨S, ⟨retract, regular, fixes⟩, ⟨change⟩⟩
    exact ⟨change ∘ retract, Subtype.val ∘ change.symm, change.continuous.comp regular,
      isometry_iff_dist_eq.mpr fun x y => change.symm.dist_eq x y, fun y => by simp [fixes]⟩
  · rintro ⟨project, sectionMap, regular, preserves, splits⟩
    let change : Y ≃ᵢ range sectionMap :=
      { toEquiv := Equiv.ofInjective sectionMap splits.injective
        isometry_toFun := fun _ _ => preserves _ _ }
    refine ⟨_, ⟨change ∘ project, change.continuous.comp regular, ?_⟩, ⟨change.symm⟩⟩
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (congrArg sectionMap (splits y))
abbrev IsometricRetractCriterion := @problem_9_1_108

theorem problem_9_1_109 {I : Type*} [Countable I] {A : I → Type*}
    [∀ i, PseudoMetricSpace (A i)] [CompleteSpace (∀ i, A i)]
    (anchor : ∀ i, A i) (coordinate : I) : CompleteSpace (A coordinate) := by
  classical
  apply completeWithSection (continuous_apply coordinate)
    (sectionMap := fun value => Function.update anchor coordinate value)
  · apply uniformContinuous_pi.mpr
    intro i
    by_cases equal : i = coordinate
    · subst i
      simp only [Function.update_self]
      exact uniformContinuous_id
    · simpa [Function.update_of_ne equal] using
        (uniformContinuous_const : UniformContinuous (fun _ : A coordinate => anchor i))
  · intro value; exact Function.update_self _ _ _
abbrev CompleteInhabitedProductHasCompleteFactors := @problem_9_1_109

theorem problem_9_1_114 (separated : USemimetric X) : CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro terms small
  by_cases stationary : ∃ n, ∀ k ≥ n, dist (terms n) (terms k) = 0
  · obtain ⟨n, tail⟩ := stationary
    refine ⟨terms n, Metric.tendsto_nhds.mpr fun ε positive => ?_⟩
    filter_upwards [eventually_ge_atTop n] with k later
    rwa [dist_comm, tail k later]
  push Not at stationary
  choose later beyond different using stationary
  have pairs : Chapter07.SmallPairs terms (terms ∘ later) := by
    refine ⟨fun n => lt_of_le_of_ne dist_nonneg (different n).symm, ?_⟩
    apply Metric.tendsto_nhds.mpr
    intro ε positive
    obtain ⟨start, close⟩ := Metric.cauchySeq_iff.mp small ε positive
    filter_upwards [eventually_ge_atTop start] with n large
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact close n large (later n) (large.trans (beyond n))
  obtain ⟨x, cluster⟩ := Chapter07.problem_7_1_117.mp separated _ _ pairs
  exact ⟨x, le_nhds_of_cauchy_adhp small cluster⟩
abbrev UniformSeparationImpliesComplete := @problem_9_1_114

end Wilansky.TopologyForAnalysis.Chapter09
