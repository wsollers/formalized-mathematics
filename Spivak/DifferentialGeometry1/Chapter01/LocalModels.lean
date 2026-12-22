import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.ChartedSpace

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter01
open Set Metric Topology
variable {M : Type*} [MetricSpace M]

/-- The Euclidean metric on n real coordinates, including dimension zero. -/
abbrev p016_l03 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev RealSpace := @p016_l03

/-- A neighborhood of the point is homeomorphic to the entire model. -/
def p016_l12 (x : M) (n : ℕ) : Prop := ∃ U ∈ 𝓝 x, Nonempty (↥U ≃ₜ RealSpace n)
abbrev EuclideanAt := @p016_l12

/-- The dimension may depend on the point. -/
def p016_l12_space (M : Type*) [MetricSpace M] : Prop := ∀ x : M, ∃ n, EuclideanAt x n
abbrev IsManifoldSpace := @p016_l12_space

/-- Euclidean space satisfies the neighborhood condition. -/
theorem p016_l17 (n : ℕ) : IsManifoldSpace (RealSpace n) :=
  fun _ => ⟨n, univ, Filter.univ_mem, ⟨Homeomorph.Set.univ _⟩⟩
abbrev EuclideanExample := @p016_l17

/-- The open unit ball is homeomorphic to the model. -/
theorem p016_l30 (n : ℕ) : Nonempty (↥(ball (0 : RealSpace n) 1) ≃ₜ RealSpace n) :=
  ⟨Homeomorph.unitBall.symm⟩
abbrev BallExample := @p016_l30

/-- A single dimension works everywhere. -/
def p019_l20 (M : Type*) [MetricSpace M] (n : ℕ) : Prop := ∀ x : M, EuclideanAt x n
abbrev ConstantDimension := @p019_l20

/-- Compact subsets of discrete spaces are finite. -/
theorem p019_l24 [DiscreteTopology M] {s : Set M} (h : IsCompact s) : s.Finite := h.finite_of_discrete
abbrev CompactDiscrete := @p019_l24

/-- Closed upper half-space in dimension n+1. -/
def p034_l14 (n : ℕ) : Set (RealSpace (n + 1)) := {x | 0 ≤ x (Fin.last n)}
abbrev HalfSpace := @p034_l14

/-- Each point has a full-space or a closed half-space neighborhood. -/
def p034_l16 (M : Type*) [MetricSpace M] : Prop := ∀ x : M,
  (∃ n, EuclideanAt x n) ∨ ∃ (n : ℕ) (U : Set M), U ∈ 𝓝 x ∧ Nonempty (↥U ≃ₜ ↥(HalfSpace n))
abbrev WithBoundary := @p034_l16

/-- Corrected on PDF 507:4–8: no neighborhood modeled on full space. -/
def p034_l22 (M : Type*) [MetricSpace M] : Set M := {x | ¬ ∃ n, EuclideanAt x n}
abbrev ManifoldBoundary := @p034_l22

/-- A manifold has no boundary in this intrinsic sense. -/
theorem p034_l23 (h : IsManifoldSpace M) : ManifoldBoundary M = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx (h x)
abbrev EmptyBoundary := @p034_l23

/-- Problem 3(a) · Local compactness with a fixed locally compact chart model. -/
theorem p035_l13 (H : Type*) [TopologicalSpace H] [ChartedSpace H M] [LocallyCompactSpace H] : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
abbrev ChartLocalCompactness := @p035_l13

/-- Problem 3(b) · Local path connectedness with a fixed locally path connected model. -/
theorem p035_l14 (H : Type*) [TopologicalSpace H] [ChartedSpace H M] [LocallyPathConnectedSpace H] : LocallyPathConnectedSpace M :=
  ChartedSpace.locallyPathConnectedSpace H M
abbrev ChartLocalPathConnectedness := @p035_l14

/-- Problem 4(e) · Local connectedness with a fixed locally connected model. -/
theorem p035_l29 (H : Type*) [TopologicalSpace H] [ChartedSpace H M] [LocallyConnectedSpace H] : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
abbrev ChartLocalConnectedness := @p035_l29

end Spivak.DifferentialGeometry1.Chapter01
