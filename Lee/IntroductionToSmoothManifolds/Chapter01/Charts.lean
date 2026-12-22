import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.LocallyFinite

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter01

open TopologicalSpace

variable {M : Type*} [TopologicalSpace M]

def p020_l34 (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)
abbrev TopologicalManifold := @p020_l34

abbrev p022_l20 (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))
abbrev CoordinateChart := @p022_l20

def p022_l24 {n : ℕ} (e : p022_l20 n M) (p : M) : Prop := p ∈ e.source ∧ e p = 0
abbrev CenteredChart := @p022_l24

theorem proposition_1_11_a {n : ℕ} (h : p020_l34 n M) : LocallyPathConnectedSpace M := by
  obtain ⟨_, _, ⟨charts⟩⟩ := h
  letI := charts
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
abbrev LocallyPathConnectedManifold := @proposition_1_11_a

theorem proposition_1_11_c {n : ℕ} (h : p020_l34 n M) (x : M) :
    pathComponent x = connectedComponent x := by
  letI := proposition_1_11_a h
  exact pathComponent_eq_connectedComponent x
abbrev PathComponentIsComponent := @proposition_1_11_c

theorem proposition_1_12 {n : ℕ} (h : p020_l34 n M) : LocallyCompactSpace M := by
  obtain ⟨_, _, ⟨charts⟩⟩ := h
  letI := charts
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
abbrev ManifoldLocallyCompact := @proposition_1_12

abbrev p027_l15 {ι : Type*} (U : ι → Set M) := LocallyFinite U
abbrev LocallyFiniteFamily := @p027_l15

theorem lemma_1_13_a {ι : Type*} {U : ι → Set M} (h : LocallyFinite U) :
    LocallyFinite (fun i => closure (U i)) := h.closure
abbrev LocallyFiniteClosures := @lemma_1_13_a

theorem lemma_1_13_b {ι : Type*} {U : ι → Set M} (h : LocallyFinite U) :
    closure (⋃ i, U i) = ⋃ i, closure (U i) := h.closure_iUnion
abbrev ClosureOfLocallyFiniteUnion := @lemma_1_13_b

theorem lemma_1_13 {ι : Type*} {U : ι → Set M} (h : LocallyFinite U) :
    LocallyFinite (fun i => closure (U i)) ∧ closure (⋃ i, U i) = ⋃ i, closure (U i) :=
  ⟨lemma_1_13_a h, lemma_1_13_b h⟩
abbrev ClosureLaws := @lemma_1_13

theorem exercise_1_14 (family : Set (Set M)) (h : LocallyFinite (fun U : family => (U : Set M))) :
    LocallyFinite (fun U : family => closure (U : Set M)) ∧
    closure (⋃ U : family, (U : Set M)) = ⋃ U : family, closure (U : Set M) := lemma_1_13 h
abbrev ProveClosureLaws := @exercise_1_14

theorem problem_1_3 (n : ℕ) [T2Space M] [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    p020_l34 n M ↔ SigmaCompactSpace M := by
  constructor
  · intro h
    letI := h.2.1
    letI := proposition_1_12 h
    infer_instance
  · intro h
    letI := h
    exact ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanSpace ℝ (Fin n)) M, ⟨charts⟩⟩
abbrev ManifoldIffSigmaCompact := @problem_1_3

end Lee.IntroductionToSmoothManifolds.Chapter01
