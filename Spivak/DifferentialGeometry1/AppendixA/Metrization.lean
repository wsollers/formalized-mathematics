import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.EMetricSpace.Paracompact

noncomputable section
namespace Spivak.DifferentialGeometry1.AppendixA
open Topology TopologicalSpace
variable {M : Type*} [TopologicalSpace M]

/-- The appendix permits a point-dependent Euclidean dimension without assuming metrizability. -/
def p474_l03 (M : Type*) [TopologicalSpace M] : Prop := T2Space M ∧ ∀ x : M,
  ∃ (n : ℕ) (U : Set M), U ∈ 𝓝 x ∧ Nonempty (↥U ≃ₜ EuclideanSpace ℝ (Fin n))
abbrev HausdorffManifold := @p474_l03

/-- A Hausdorff space with locally compact chart model is regular. -/
theorem p474_l17 (H : Type*) [TopologicalSpace H] [ChartedSpace H M] [LocallyCompactSpace H]
    [T2Space M] : RegularSpace M := by
  letI := ChartedSpace.locallyCompactSpace H M
  infer_instance
abbrev ChartRegularity := @p474_l17

/-- For a locally connected model, every component is open. -/
theorem p474_l23 (H : Type*) [TopologicalSpace H] [ChartedSpace H M] [LocallyConnectedSpace H]
    (x : M) : IsOpen (connectedComponent x) := by
  letI := ChartedSpace.locallyConnectedSpace H M
  exact isOpen_connectedComponent
abbrev OpenComponent := @p474_l23

/-- A compact Hausdorff manifold with a fixed finite-dimensional model is metrizable. -/
theorem p474_l32 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [CompactSpace M] [T2Space M] : MetrizableSpace M := Manifold.metrizableSpace I M
abbrev CompactMetrization := @p474_l32

/-- σ-compactness gives second countability for a second-countable model. -/
theorem p475_l02 (H : Type*) [TopologicalSpace H] [ChartedSpace H M] [SecondCountableTopology H]
    [SigmaCompactSpace M] : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
abbrev SigmaToCountable := @p475_l02

/-- Urysohn metrization for an individual regular Hausdorff second-countable component. -/
theorem p475_l04 [T3Space M] [SecondCountableTopology M] : MetrizableSpace M :=
  metrizableSpace_of_t3_secondCountable M
abbrev CountableMetrization := @p475_l04

/-- Every metrizable space is paracompact. -/
theorem p475_l05 [MetrizableSpace M] : ParacompactSpace M := by
  letI : MetricSpace M := metrizableSpaceMetric M
  infer_instance
abbrev MetricParacompact := @p475_l05

/-- Local compactness and σ-compactness suffice in the Hausdorff case. -/
theorem p475_l21 [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] : ParacompactSpace M :=
  inferInstance
abbrev SigmaParacompact := @p475_l21

/-- A non-paracompact space admits no compatible metric. -/
theorem p489_l03 (h : ¬ParacompactSpace M) : ¬MetrizableSpace M := by
  intro hm
  exact h (MetricParacompact (M := M))
abbrev NoCompatibleMetric := @p489_l03

end Spivak.DifferentialGeometry1.AppendixA
