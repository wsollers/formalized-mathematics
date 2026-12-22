import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter02
open Set Topology Function
open scoped Manifold ContDiff
variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace P Z]

/-- An indexed smooth partition of unity on the entire manifold. -/
abbrev p066_l24 (ι : Type*) (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] := SmoothPartitionOfUnity ι I M univ
abbrev SmoothPartition := @p066_l24

/-- Corollary 16 · Subordination for a Hausdorff σ-compact manifold. -/
theorem p067_l24 (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {ι : Type*} (U : ι → Set M)
    (ho : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i) :
    ∃ f : SmoothPartition ι I M, f.IsSubordinate U :=
  SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U ho hc
abbrev SubordinatePartition := @p067_l24

/-- Theorem 17 · A compact smooth manifold embeds in a finite-dimensional Euclidean space. -/
theorem p067_l32 (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧ IsClosedEmbedding e ∧
      ∀ p, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e p) :=
  exists_embedding_euclidean_of_compact (I := I) (M := M)
abbrev CompactEmbedding := @p067_l32

end Spivak.DifferentialGeometry1.Chapter02
