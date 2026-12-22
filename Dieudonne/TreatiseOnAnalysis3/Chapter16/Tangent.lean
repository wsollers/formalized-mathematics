import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter16
open Function Topology
open scoped Manifold ContDiff

variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K P : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ L P}
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace H X] [ChartedSpace K Y] [ChartedSpace P Z] {r : ℕ∞ω}

/-- 16.5 · Rank is the dimension of the image of the tangent map. -/
def p043_l18 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : X → Y) (x : X) : ℕ :=
  Module.finrank ℝ (LinearMap.range (mfderiv I J f x).toLinearMap)
abbrev RankAt := @p043_l18

/-- 16.5.4 · Chain rule, needing differentiability only at the two relevant points. -/
theorem p043_l24 {f : X → Y} {g : Y → Z} (x : X) (hf : MDifferentiableAt I J f x)
    (hg : MDifferentiableAt J D g (f x)) :
    mfderiv I D (g ∘ f) x = (mfderiv J D g (f x)).comp (mfderiv I J f x) :=
  mfderiv_comp x hg hf
abbrev TangentChainRule := @p043_l24

/-- 16.6.2 · Both projections are smooth. -/
theorem p054_l03 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N] :
    ContMDiff (I.prod J) I ∞ (@Prod.fst M N) ∧ ContMDiff (I.prod J) J ∞ (@Prod.snd M N) :=
  ⟨contMDiff_fst, contMDiff_snd⟩
abbrev ProductProjections := @p054_l03

/-- 16.6.4 · Pair two maps from the same source. -/
theorem p054_l22 {f : X → Y} {g : X → Z} (hf : ContMDiff I J r f) (hg : ContMDiff I D r g) :
    ContMDiff I (J.prod D) r (fun x => (f x, g x)) := hf.prodMk hg
abbrev PairOfMaps := @p054_l22

/-- 16.6.5 · Product of two maps of the same regularity. -/
theorem p054_l30 {V Q N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Q] [TopologicalSpace N] [ChartedSpace Q N] {A : ModelWithCorners ℝ V Q}
    {f : X → Y} {g : Z → N} (hf : ContMDiff I J r f) (hg : ContMDiff D A r g) :
    ContMDiff (I.prod D) (J.prod A) r (Prod.map f g) := hf.prodMap hg
abbrev ProductOfMaps := @p054_l30

/-- 16.7.1 · The rank of a smooth map is constant near the specified point. -/
def p055_l32 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : X → Y) (x : X) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ᶠ y in 𝓝 x, RankAt I J f y = RankAt I J f x
abbrev SubimmersionAt := @p055_l32

/-- 16.7.1 · Differential condition for an immersion at a point. -/
def p055_l36 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : X → Y) (x : X) : Prop :=
  ContMDiff I J ∞ f ∧ Injective (mfderiv I J f x)
abbrev ImmersiveAt := @p055_l36

/-- 16.7.1 · Differential condition for a submersion at a point. -/
def p056_l03 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : X → Y) (x : X) : Prop :=
  ContMDiff I J ∞ f ∧ Surjective (mfderiv I J f x)
abbrev SubmersiveAt := @p056_l03

/-- 16.7.2 · Immersions compose, evaluated at one point. -/
theorem p056_l15 {f : X → Y} {g : Y → Z} {x : X} (hf : ImmersiveAt I J f x)
    (hg : ImmersiveAt J D g (f x)) : ImmersiveAt I D (g ∘ f) x := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  rw [TangentChainRule x (hf.1.mdifferentiableAt (by simp)) (hg.1.mdifferentiableAt (by simp))]
  exact hg.2.comp hf.2
abbrev ImmersionsCompose := @p056_l15

/-- 16.7.2 · Submersions compose, evaluated at one point. -/
theorem p056_l15_sub {f : X → Y} {g : Y → Z} {x : X} (hf : SubmersiveAt I J f x)
    (hg : SubmersiveAt J D g (f x)) : SubmersiveAt I D (g ∘ f) x := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  rw [TangentChainRule x (hf.1.mdifferentiableAt (by simp)) (hg.1.mdifferentiableAt (by simp))]
  exact hg.2.comp hf.2
abbrev SubmersionsCompose := @p056_l15_sub

/-- 16.8.4 · An immersion inducing the subspace topology on its image. -/
def p060_l23 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (f : X → Y) : Prop :=
  IsEmbedding f ∧ ∀ x, ImmersiveAt I J f x
abbrev SmoothEmbedding := @p060_l23

/-- 16.25.1 · Compact whole-manifold case of the embedding theorem. -/
theorem p201_l36 (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] [IsManifold I ∞ X]
    [T2Space X] [CompactSpace X] :
    ∃ (n : ℕ) (f : X → EuclideanSpace ℝ (Fin n)),
      SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f := by
  obtain ⟨n, f, hs, he, hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := X)
  exact ⟨n, f, he.isEmbedding, fun x => ⟨hs, hi x⟩⟩
abbrev CompactEmbedding := @p201_l36

end Dieudonne.TreatiseOnAnalysis3.Chapter16
