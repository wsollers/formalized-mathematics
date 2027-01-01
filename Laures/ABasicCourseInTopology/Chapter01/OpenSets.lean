import Laures.ABasicCourseInTopology.Chapter01.MetricChanges
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Filter Topology TopologicalSpace

variable {X Y : Type*}

abbrev definition_1_2_1 (X : Type*) := TopologicalSpace X
abbrev TopologyStructure := definition_1_2_1

theorem definition_1_2_1_laws [TopologicalSpace X] :
    IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) ∧
    (∀ S : Set (Set X), S.Finite → (∀ U ∈ S, IsOpen U) → IsOpen (⋂₀ S)) ∧
    (∀ S : Set (Set X), (∀ U ∈ S, IsOpen U) → IsOpen (⋃₀ S)) :=
  ⟨isOpen_empty, isOpen_univ, fun _ hf => hf.isOpen_sInter, fun _ => isOpen_sUnion⟩
abbrev OpenFamilyLaws := @definition_1_2_1_laws

theorem definition_1_2_1_nhds [TopologicalSpace X] (x : X) (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ V ⊆ U, IsOpen V ∧ x ∈ V := mem_nhds_iff
abbrev OpenCoreNeighbourhood := @definition_1_2_1_nhds

theorem remark_1_2_2 [TopologicalSpace X] (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, U ∈ 𝓝 x := isOpen_iff_mem_nhds
abbrev NeighbourhoodOfEveryMember := @remark_1_2_2

abbrev example_1_2_4 (X : Type*) [MetricSpace X] : TopologicalSpace X := inferInstance
abbrev MetricTopology := example_1_2_4

theorem example_1_2_4_inter [MetricSpace X] (x : X) :
    (⋂ r > (0 : ℝ), Metric.ball x r) = {x} := by
  rw [Metric.biInter_gt_ball, Metric.closedBall_zero]
abbrev AllPositiveBalls := @example_1_2_4_inter

theorem example_1_2_4_real (x : ℝ) : ¬ IsOpen ({x} : Set ℝ) := by
  intro h
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp h x rfl
  have hm : x + r/2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have he : x + r/2 = x := hsub hm
  linarith
abbrev RealSingletonNotOpen := example_1_2_4_real

theorem example_1_2_4_same :
    ∃ m : MetricSpace ℝ, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ℝ) ∧ @dist ℝ m.toPseudoMetricSpace.toDist 1 0 ≠ dist (1 : ℝ) 0 := by
  let m := metricOf (exercise_1_1_3_metric (X := ℝ)).1
  refine ⟨m, ?_, ?_⟩
  · apply TopologicalSpace.ext
    funext S
    apply propext
    have eq (x : ℝ) (r : ℝ) (hr : 0 < r) :
        {y : ℝ | squash (dist y x) < squash r} = Metric.ball x r := by
      ext y
      rw [mem_setOf_eq, Metric.mem_ball, ← not_le, squash_le hr.le dist_nonneg, not_le]
    rw [@Metric.isOpen_iff _ m.toPseudoMetricSpace, Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨r,hr,hs⟩ := h x hx
      refine ⟨r,hr,fun y hy => hs ?_⟩
      change squash (dist y x) < r
      exact lt_of_le_of_lt (div_le_self dist_nonneg (le_add_of_nonneg_right dist_nonneg)) hy
    · intro h x hx
      obtain ⟨r,hr,hs⟩ := h x hx
      refine ⟨squash r, by unfold squash; positivity, ?_⟩
      change {y : ℝ | squash (dist y x) < squash r} ⊆ S
      rwa [eq x r hr]
  · change squash (dist (1 : ℝ) 0) ≠ dist (1 : ℝ) 0
    norm_num [squash]
abbrev DistinctMetricsSameTopology := example_1_2_4_same

theorem example_1_2_5 (X : Type*) :
    letI := metricOf (example_1_1_2_discrete X)
    DiscreteTopology X ∧ ∀ U : Set X, IsOpen U := by
  classical
  letI := metricOf (example_1_1_2_discrete X)
  have h (U : Set X) : IsOpen U := by
    refine Metric.isOpen_iff.mpr fun x hx => ⟨1, one_pos, fun y hy => ?_⟩
    change zeroOne y x < 1 at hy
    by_cases he : y = x
    · exact he.symm ▸ hx
    · simp [zeroOne, he] at hy
  exact ⟨discreteTopology_iff_forall_isOpen.mpr h,h⟩
abbrev UnitDiscreteTopology := example_1_2_5

theorem example_1_2_6 [TopologicalSpace X] [IndiscreteTopology X] (U : Set X) :
    IsOpen U ↔ U = ∅ ∨ U = univ := IndiscreteTopology.isOpen_iff U
abbrev IndiscreteOpens := @example_1_2_6

theorem p019_l20 (s t : TopologicalSpace X) :
    (∀ U, s.IsOpen U → t.IsOpen U) ↔ Continuous[t,s] id := continuous_id_iff_le.symm
abbrev RefinementByIdentity := @p019_l20

theorem p019_l25 (s : TopologicalSpace X) : ⊥ ≤ s ∧ s ≤ ⊤ := ⟨bot_le, le_top⟩
abbrev ExtremeTopologies := @p019_l25

theorem definition_1_2_7 [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (x : X) :
    (ContinuousAt f x ↔ ∀ V ∈ 𝓝 (f x), f ⁻¹' V ∈ 𝓝 x) ∧
    (Continuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V)) ∧
    (Continuous f ↔ ∀ y, ContinuousAt f y) :=
  ⟨continuousAt_def, continuous_def, continuous_iff_continuousAt⟩
abbrev TopologicalContinuity := @definition_1_2_7

abbrev p020_l19 (X : Type*) [TopologicalSpace X] := MetrizableSpace X
abbrev Metrizability := p020_l19

theorem p020_l20 (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    FirstCountableTopology X := inferInstance
abbrev NecessaryCountability := p020_l20

abbrev p020_l22 (X : Type*) [TopologicalSpace X] := SecondCountableTopology X
abbrev SecondCountability := p020_l22

theorem p020_l21 (X : Type*) [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] :
    MetrizableSpace X := inferInstance
abbrev RegularCountableBaseMetrization := p020_l21

theorem p020_l24 :
    letI : TopologicalSpace ℝ := ⊥
    MetrizableSpace ℝ ∧ ¬ SecondCountableTopology ℝ := by
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  refine ⟨inferInstance, fun h => ?_⟩
  exact (not_countable (α := ℝ)) (separableSpace_iff_countable.mp inferInstance)
abbrev UncountableDiscreteExample := p020_l24

theorem p020_l30 (u : ℕ → Bool) :
    letI : TopologicalSpace Bool := ⊤
    Tendsto u atTop (𝓝 false) ∧ Tendsto u atTop (𝓝 true) := by
  letI : TopologicalSpace Bool := ⊤
  letI : IndiscreteTopology Bool := ⟨rfl⟩
  simp [IndiscreteTopology.nhds_eq, Tendsto]
abbrev IndiscreteDoubleLimit := p020_l30

theorem p020_l31 [TopologicalSpace X] [T2Space X] {u : ℕ → X} {x y : X}
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto u atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique hx hy
abbrev HausdorffSequenceUniqueness := @p020_l31

theorem exercise_1_2_11 (S : Set (CofiniteTopology X)) : IsOpen S ↔ S = ∅ ∨ Sᶜ.Finite :=
  CofiniteTopology.isOpen_iff'
abbrev CofiniteOpenFamily := @exercise_1_2_11

def orderPieces (X : Type*) [LinearOrder X] : Set (Set X) :=
  {U | (∃ a b, U = Ioo a b) ∨ (∃ k, IsLeast univ k ∧ U = Ioi k) ∨
    (∃ g, IsGreatest univ g ∧ U = Iio g)}

theorem exercise_1_2_12_counterexample :
    ¬ ∃ S ⊆ orderPieces (Fin 1), ⋃₀ S = univ := by
  rintro ⟨S,hS,he⟩
  have h : (0 : Fin 1) ∈ ⋃₀ S := he.symm ▸ mem_univ _
  obtain ⟨U,hU,hx⟩ := mem_sUnion.mp h
  rcases hS hU with ⟨a,b,rfl⟩ | ⟨k,_,rfl⟩ | ⟨g,_,rfl⟩
  · exact hx.1.ne (Subsingleton.elim _ _)
  · exact (mem_Ioi.mp hx).ne (Subsingleton.elim _ _)
  · exact (mem_Iio.mp hx).ne (Subsingleton.elim _ _)
abbrev MissingEndpointCounterexample := exercise_1_2_12_counterexample

-- All open rays are used as a subbasis because of Errata Laures-002.
theorem exercise_1_2_12_corrected [LinearOrder X] [TopologicalSpace X] [OrderTopology X] :
    (inferInstance : TopologicalSpace X) =
      generateFrom {U | (∃ a, U = Ioi a) ∨ (∃ b, U = Iio b)} := by
  rw [OrderTopology.topology_eq_generate_intervals (α := X), Preorder.topology]
  apply congrArg generateFrom
  ext U
  change (∃ a, U = Ioi a ∨ U = Iio a) ↔ _
  exact exists_or
abbrev AllRaysOrderTopology := @exercise_1_2_12_corrected

end Laures.ABasicCourseInTopology.Chapter01
