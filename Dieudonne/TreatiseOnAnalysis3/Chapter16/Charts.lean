import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter16
open Set
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X]

/-- 16.1 · A chart of dimension n has open domain and open coordinate range. -/
abbrev p021_l20 (n : ℕ) (M : Type*) [TopologicalSpace M] :=
  OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
abbrev EuclideanChart := @p021_l20

/-- 16.1 · Coordinate in the chosen frame, evaluated on the domain. -/
def p023_l09 {n : ℕ} (c : EuclideanChart n X) (i : Fin n) (a : c.source) : ℝ := c a i
abbrev LocalCoordinate := @p023_l09

/-- 16.1.4(i) · Local compactness and local connectedness transfer from the model. -/
theorem p023_l21 (H : Type*) [TopologicalSpace H] [LocallyCompactSpace H] [LocallyConnectedSpace H]
    [ChartedSpace H X] : LocallyCompactSpace X ∧ LocallyConnectedSpace X :=
  ⟨ChartedSpace.locallyCompactSpace H X, ChartedSpace.locallyConnectedSpace H X⟩
abbrev LocalCompactnessAndConnectedness := @p023_l21

/-- 16.1 · Purity means constant local dimension, including on the empty space. -/
def p024_l05 (d : X → ℕ) : Prop := ∀ x y, d x = d y
abbrev PureDimension := @p024_l05

/-- 16.2.3 · Stereographic projection omits exactly its pole and covers the whole hyperplane. -/
theorem p026_l18 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : V} (h : ‖v‖ = 1) : (stereographic h).source = {⟨v, by simp [h]⟩}ᶜ ∧
      (stereographic h).target = univ :=
  ⟨stereographic_source h, stereographic_target h⟩
abbrev StereographicChart := @p026_l18

variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace H X] [ChartedSpace K Y] [ChartedSpace P Z] {r : ℕ∞ω}

/-- 16.2 · Existence of a smooth equivalence with smooth inverse. -/
abbrev p028_l02 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N] := Nonempty (M ≃ₘ⟮I, J⟯ N)
abbrev Diffeomorphic := @p028_l02

/-- 16.3 · Finite and infinite orders of manifold differentiability. -/
abbrev p030_l11 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (p : ℕ∞ω)
    (f : X → Y) := ContMDiff I J p f
abbrev DifferentiableOfOrder := @p030_l11

/-- 16.3.2 · Addition, multiplication and inversion away from zero preserve regularity. -/
theorem p031_l20 {f g : X → ℝ} (hf : ContMDiff I 𝓘(ℝ) r f) (hg : ContMDiff I 𝓘(ℝ) r g) :
    ContMDiff I 𝓘(ℝ) r (f + g) ∧ ContMDiff I 𝓘(ℝ) r (f * g) ∧
      ((∀ x, f x ≠ 0) → ContMDiff I 𝓘(ℝ) r (fun x => (f x)⁻¹)) :=
  ⟨hf.add hg, hf.mul hg, fun hn => hf.inv₀ hn⟩
abbrev ScalarCalculus := @p031_l20

/-- 16.3.3(i) · Smoothness of a composite with the same order on both factors. -/
theorem p031_l25 {f : X → Y} {g : Y → Z} (hf : ContMDiff I J r f) (hg : ContMDiff J D r g) :
    ContMDiff I D r (g ∘ f) := hg.comp hf
abbrev CompositeRegularity := @p031_l25

/-- 16.3.3(ii) · For a specified bijection, package precisely the two regularity conditions. -/
theorem p031_l28 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (e : X ≃ Y) :
    (∃ φ : X ≃ₘ⟮I, J⟯ Y, φ.toEquiv = e) ↔ ContMDiff I J ∞ e ∧ ContMDiff J I ∞ e.symm := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.contMDiff, φ.symm.contMDiff⟩
  · rintro ⟨hf, hg⟩
    exact ⟨⟨e, hf, hg⟩, rfl⟩
abbrev SmoothEquivalenceCriterion := @p031_l28

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

/-- 16.4.1 · A smooth partition subordinate to an open cover; no countability restriction needed. -/
theorem p035_l22 (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i) :
    ∃ f : SmoothPartitionOfUnity ι I X univ, f.IsSubordinate U :=
  SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U ho hc
abbrev SubordinatePartition := @p035_l22

/-- 16.4.2 · Partition on a compact set, with support and sum bounds in the bundled definition. -/
theorem p036_l34 (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] {s : Set X} (hs : IsCompact s)
    {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : s ⊆ ⋃ i, U i) :
    ∃ f : SmoothPartitionOfUnity ι I X s, f.IsSubordinate U :=
  SmoothPartitionOfUnity.exists_isSubordinate I hs.isClosed U ho hc
abbrev CompactPartition := @p036_l34

end Dieudonne.TreatiseOnAnalysis3.Chapter16
