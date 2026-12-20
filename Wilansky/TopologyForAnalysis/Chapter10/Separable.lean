import Wilansky.TopologyForAnalysis.Chapter04.Hereditary
import Wilansky.TopologyForAnalysis.Chapter05.ProgressionSpace
import Wilansky.TopologyForAnalysis.Chapter05.SmallSpaces
import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Wilansky.TopologyForAnalysis.Chapter06.SorgenfreyPlane
import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Chapter02 Chapter04 Chapter05 Chapter06 Chapter08

theorem p205_l09 : ¬ PseudoMetrizableSpace (ℝ → ℝ) := p111_l16.2
abbrev PointwiseRealFunctionsNotPseudometrizable := p205_l09

theorem p205_l16 (M : Type*) [MetricSpace M] : FirstCountableTopology M ∧ NormalSpace M :=
  ⟨inferInstance, inferInstance⟩
abbrev MetricCountabilityAndNormality := p205_l16

abbrev p205_l18 := @theorem_6_3_4_a
abbrev CountableInitialTopologyPseudometrizable := @p205_l18

variable {X : Type*} [TopologicalSpace X]

theorem p205_l27 [RegularSpace X] {basis : Set (Set X)} (small : basis.Countable)
    (generates : IsTopologicalBasis basis) :
    ∃ tests : Set C(X, unitInterval), tests.Countable ∧
      ∀ U ∈ basis, ∀ V ∈ basis, closure U ⊆ V →
        ∃ test ∈ tests, EqOn test (fun _ => 0) U ∧ EqOn test (fun _ => 1) Vᶜ := by
  haveI := generates.secondCountableTopology small
  let pairs := {p ∈ basis ×ˢ basis | closure p.1 ⊆ p.2}
  haveI : Countable pairs := ((small.prod small).mono (sep_subset _ _)).to_subtype
  have separate (pair : pairs) : ∃ test : C(X, unitInterval),
      EqOn test (fun _ => 0) pair.val.1 ∧ EqOn test (fun _ => 1) pair.val.2ᶜ := by
    obtain ⟨f, zero, one, bounds⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_closure (generates.isOpen pair.property.1.2).isClosed_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.mpr pair.property.2))
    exact ⟨⟨fun x => ⟨f x, bounds x⟩, f.continuous.subtype_mk _⟩,
      fun _ member => Subtype.ext (zero (subset_closure member)),
      fun _ outside => Subtype.ext (one outside)⟩
  choose test good using separate
  exact ⟨range test, countable_range _, fun U hU V hV within =>
    let pair : pairs := ⟨(U,V), ⟨hU,hV⟩, within⟩
    ⟨test pair, mem_range_self _, good pair⟩⟩
abbrev CountableBasisPairSeparators := @p205_l27

theorem p206_l13 [RegularSpace X] [SecondCountableTopology X] :
    ∃ tests : Set C(X, unitInterval), tests.Countable ∧
      IsInducing (fun x : X => fun test : tests => test.val x) := by
  obtain ⟨basis, small, _, generates⟩ := exists_countable_basis X
  obtain ⟨tests, countable, separates⟩ := p205_l27 small generates
  let joint := fun x : X => fun test : tests => test.val x
  have continuous : Continuous joint := continuous_pi fun test => test.val.continuous
  refine ⟨tests, countable, isInducing_iff_nhds.mpr fun x =>
    le_antisymm (map_le_iff_le_comap.mp (continuous.tendsto x)) ?_⟩
  intro N near
  obtain ⟨V, basicV, inV, within⟩ := generates.mem_nhds_iff.mp near
  obtain ⟨W, around, shrunk⟩ := exists_mem_nhds_isClosed_subset
    ((generates.isOpen basicV).mem_nhds inV)
  obtain ⟨U, basicU, inU, smaller⟩ := generates.mem_nhds_iff.mp around
  obtain ⟨f, chosen, zero, one⟩ := separates U basicU V basicV
    ((closure_minimal smaller shrunk.1).trans shrunk.2)
  let index : tests := ⟨f,chosen⟩
  refine mem_comap.mpr ⟨{g : tests → unitInterval | g index ≠ 1},
    (continuous_apply index).continuousAt (isOpen_compl_singleton.mem_nhds
      (show f x ≠ 1 by rw [zero inU]; exact zero_ne_one)), ?_⟩
  exact fun _ hit => within (Classical.byContradiction fun outside => hit (one outside))
abbrev InitialTopologyFromCountablyManyIntervalMaps := @p206_l13

theorem theorem_10_1_1 [RegularSpace X] [SecondCountableTopology X] :
    PseudoMetrizableSpace X := by
  obtain ⟨tests, small, induces⟩ := p206_l13 (X := X)
  haveI := small.to_subtype
  exact induces.pseudoMetrizableSpace
abbrev UrysohnPseudometrization := @theorem_10_1_1

theorem corollary_10_1_1 [SeparableSpace X] :
    PseudoMetrizableSpace X ↔ SecondCountableTopology X ∧ RegularSpace X := by
  constructor
  · intro compatible
    letI := pseudoMetrizableSpacePseudoMetric X
    exact ⟨(theorem_5_3_1 X).mp inferInstance, inferInstance⟩
  · rintro ⟨countable, regular⟩
    exact theorem_10_1_1
abbrev SeparablePseudometrizationCriterion := @corollary_10_1_1

theorem p206_l42 [T3Space X] [SecondCountableTopology X] : MetrizableSpace X := by
  haveI := theorem_10_1_1 (X := X)
  infer_instance
abbrev SecondCountableRegularHausdorffMetrizable := @p206_l42

theorem corollary_10_1_2 [T3Space X] [SecondCountableTopology X] :
    ∃ e : X → ℕ → unitInterval, IsEmbedding e := by
  haveI := p206_l42 (X := X)
  letI := metrizableSpaceMetric X
  exact problem_6_6_203
abbrev SecondCountableTThreeHilbertCubeEmbedding := @corollary_10_1_2

theorem p206_l54 :
    letI : TopologicalSpace Bool := WeakBy (fun _ : Bool => (0 : ℝ))
    ¬ T1Space Bool ∧ ∀ (Y : Type*) [TopologicalSpace Y] [T1Space Y] (f : Bool → Y),
      ¬ IsEmbedding f := by
  letI : TopologicalSpace Bool := WeakBy (fun _ : Bool => (0 : ℝ))
  have fails : ¬ T1Space Bool := by
    intro separated
    have closed := isClosed_singleton (x := true)
    obtain ⟨K, _, equation⟩ := isClosed_induced_iff.mp closed
    exact Bool.false_ne_true (show false ∈ ({true} : Set Bool) by
      rw [← equation]; exact (show true ∈ (fun _ : Bool => (0 : ℝ)) ⁻¹' K by simp [equation]))
  exact ⟨fails, fun _ _ _ _ embedding => fails embedding.t1Space⟩
abbrev MetricTestWithoutSeparatedEmbedding := p206_l54

theorem p206_l59 : SeparableSpace (Beta ℕ) ∧ LindelofSpace (Beta ℕ) ∧
    CompactSpace (Beta ℕ) ∧ T4Space (Beta ℕ) ∧ ¬ MetrizableSpace (Beta ℕ) :=
  ⟨SeparableSpace.of_denseRange _ etaDense, inferInstance, inferInstance, inferInstance,
    fun compatible => not_compactSpace_iff.mpr (inferInstanceAs (NoncompactSpace ℕ))
      (corollary_8_3_1 (X := ℕ))⟩
abbrev SeparableCompactLindelofNonmetrizableBeta := p206_l59

theorem p207_l09 [CompactSpace X] : (T2Space X ↔ T3Space X) ∧ (T3Space X ↔ T4Space X) :=
  ⟨⟨fun _ => inferInstance, fun _ => inferInstance⟩, ⟨fun _ => inferInstance, fun _ => inferInstance⟩⟩
abbrev CompactSeparationEquivalences := @p207_l09

theorem p207_l11 : SecondCountableTopology X ∧ T3Space X ↔
    SeparableSpace X ∧ MetrizableSpace X := by
  constructor
  · rintro ⟨countable, separated⟩
    exact ⟨inferInstance, p206_l42⟩
  · rintro ⟨separable, compatible⟩
    exact ⟨(corollary_10_1_1.mp inferInstance).1, inferInstance⟩
abbrev SeparableMetrizableExactlySecondCountableTThree := @p207_l11

theorem problem_10_1_1 [CompactSpace X] [T2Space X] :
    MetrizableSpace X ↔ SecondCountableTopology X :=
  ⟨fun _ => inferInstance, fun _ => p206_l42⟩
abbrev CompactHausdorffMetrizationCriterion := @problem_10_1_1

theorem problem_10_1_2 [Finite X] : PseudoMetrizableSpace X ↔ RegularSpace X :=
  ⟨fun _ => inferInstance, fun _ => theorem_10_1_1⟩
abbrev FinitePseudometrizationCriterion := @problem_10_1_2

theorem problem_10_1_2_note [Finite X] [T3Space X] : DiscreteTopology X := inferInstance
abbrev FiniteTThreeIsDiscrete := @problem_10_1_2_note

theorem problem_10_1_101_a :
    letI := ExcludedPointTopology false
    SecondCountableTopology Bool ∧ NormalSpace Bool ∧ ¬ PseudoMetrizableSpace Bool := by
  letI := ExcludedPointTopology false
  exact ⟨inferInstance, problem_4_1_8_b _, fun compatible =>
    problem_4_1_8_c_corrected false inferInstance⟩
abbrev NormalCountableBasisDoesNotSuffice := problem_10_1_101_a

theorem problem_10_1_101_b [SecondCountableTopology X] [T4Space X] : MetrizableSpace X :=
  p206_l42
abbrev SecondCountableTFourMetrizable := @problem_10_1_101_b

theorem problem_10_1_101_c :
    letI := ProgressionTopology
    T2Space ℕ+ ∧ SecondCountableTopology ℕ+ ∧ ¬ MetrizableSpace ℕ+ := by
  letI := ProgressionTopology
  haveI := example_5_2_8
  exact ⟨p092_l52, problem_5_2_113, fun compatible => p092_l26 (X := ℕ+) inferInstance⟩
abbrev HausdorffCountableBasisDoesNotSuffice := problem_10_1_101_c

theorem problem_10_1_102 : ¬ @SecondCountableTopology ℝ RightHalfOpenTopology := by
  letI := RightHalfOpenTopology
  haveI := example_6_7_3_a.1
  intro countable
  haveI := theorem_10_1_1 (X := ℝ)
  letI := pseudoMetrizableSpacePseudoMetric (ℝ × ℝ)
  exact example_6_7_3_c inferInstance
abbrev HalfOpenLineSquareObstructsCountableBasis := problem_10_1_102

end Wilansky.TopologyForAnalysis.Chapter10
