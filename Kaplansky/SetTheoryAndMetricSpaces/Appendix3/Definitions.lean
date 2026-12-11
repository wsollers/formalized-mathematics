import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Homeomorph.Defs

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix3
open Filter Topology
universe u v

/-- A topology is Mathlib TopologicalSpace. -/
abbrev topologicalSpace := @TopologicalSpace
abbrev TopologicalSpace := @topologicalSpace

/-- The closed-set axioms determine a topology by complementation. Use TopologicalSpace.ofClosed. -/
abbrev topologyFromClosedSets := @TopologicalSpace.ofClosed
abbrev TopologyFromClosedSets := @topologyFromClosedSets

/-- UniformSpace is the additional structure supporting uniform continuity, Cauchy filters and completeness. -/
abbrev uniformSpace := @UniformSpace
abbrev UniformSpace := @uniformSpace

/-- LindelofSpace means every open cover has a countable subcover. -/
abbrev lindelofSpace := @LindelofSpace
abbrev LindelofSpace := @lindelofSpace

/-- DiscreteTopology means every subset is open. -/
abbrev discreteTopology := @DiscreteTopology
abbrev DiscreteTopology := @discreteTopology

/-- Closed sets are Mathlib IsClosed. -/
abbrev closedSet := @IsClosed
abbrev ClosedSet := @closedSet

/-- Neighborhoods are the Mathlib nhds filter. -/
abbrev neighborhood := @nhds
abbrev Neighborhood := @neighborhood

/-- Sequence convergence is Filter.Tendsto u atTop (nhds x). -/
abbrev sequenceConverges {X : Type u} [TopologicalSpace X] (s : ℕ → X) (x : X) := Tendsto s atTop (𝓝 x)
abbrev SequenceConverges := @sequenceConverges

/-- Continuity at a point is Mathlib ContinuousAt. -/
abbrev continuousAt := @ContinuousAt
abbrev ContinuousAt := @continuousAt

/-- Continuity on the space is Mathlib Continuous. -/
abbrev continuous := @Continuous
abbrev Continuous := @continuous

/-- Homeomorphism is the Mathlib bundled homeomorphism. -/
abbrev homeomorphism := @Homeomorph
abbrev Homeomorphism := @homeomorphism

/-- SeparableSpace means existence of a countable dense subset. -/
abbrev separableSpace := @TopologicalSpace.SeparableSpace
abbrev SeparableSpace := @separableSpace

/-- SecondCountableTopology means a countable open basis. -/
abbrev secondCountableTopology := @SecondCountableTopology
abbrev SecondCountableTopology := @secondCountableTopology

/-- FirstCountableTopology means countably generated neighborhood filters. -/
abbrev firstCountableTopology := @FirstCountableTopology
abbrev FirstCountableTopology := @firstCountableTopology

/-- Sequential compactness is Mathlib IsSeqCompact on the whole space. -/
abbrev sequentialCompactness (X : Type u) [TopologicalSpace X] := IsSeqCompact (Set.univ : Set X)
abbrev SequentialCompactness := @sequentialCompactness

/-- Use Mathlib CountablyCompactSpace; its equivalence to the printed accumulation-point condition requires T1 and is separately retained. -/
abbrev countableCompactness := @CountablyCompactSpace
abbrev CountableCompactness := @countableCompactness

/-- Compactness is Mathlib CompactSpace, without an implicit Hausdorff hypothesis. -/
abbrev compactness := @CompactSpace
abbrev Compactness := @compactness

/-- Local compactness is Mathlib LocallyCompactSpace, without implicit separation assumptions. -/
abbrev localCompactness := @LocallyCompactSpace
abbrev LocalCompactness := @localCompactness

/-- For metric spaces, bounded compactness is Mathlib ProperSpace. -/
abbrev boundedCompactness := @ProperSpace
abbrev BoundedCompactness := @boundedCompactness

/-- The printed clopen-set definition permits the empty space, so use PreconnectedSpace. ConnectedSpace additionally requires nonemptiness. -/
abbrev connectedness := @PreconnectedSpace
abbrev Connectedness := @connectedness

/-- Hausdorff means Mathlib T2Space. -/
abbrev hausdorffSpace := @T2Space
abbrev HausdorffSpace := @hausdorffSpace

/-- The subspace topology is TopologicalSpace.induced under the subtype inclusion. -/
abbrev subspaceTopology := @TopologicalSpace.induced
abbrev SubspaceTopology := @subspaceTopology

/-- NormalSpace separates disjoint closed subsets by disjoint open subsets, without adding T1. -/
abbrev normalSpace := @NormalSpace
abbrev NormalSpace := @normalSpace

end Kaplansky.SetTheoryAndMetricSpaces.Appendix3

