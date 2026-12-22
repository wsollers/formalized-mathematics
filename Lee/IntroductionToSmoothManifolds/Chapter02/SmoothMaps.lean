import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter02

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

abbrev p051_l07 (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  C^∞⟮I, M; ℝ⟯
abbrev SmoothFunctions := @p051_l07

theorem exercise_2_1 (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Nonempty (CommRing C^∞⟮I, M; ℝ⟯) ∧ Nonempty (Algebra ℝ C^∞⟮I, M; ℝ⟯) ∧
    ∀ f g : C^∞⟮I, M; ℝ⟯, ∀ x : M, (f * g) x = f x * g x :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, fun _ _ _ => rfl⟩
abbrev PointwiseAlgebra := @exercise_2_1

abbrev p052_l12 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (F : M → N) :=
  ContMDiff I J ∞ F
abbrev SmoothMap := @p052_l12

theorem proposition_2_4 {F : M → N} (hF : ContMDiff I J ∞ F) : Continuous F := hF.continuous
abbrev SmoothImpliesContinuous := @proposition_2_4

theorem proposition_2_10_a (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (y : N) :
    ContMDiff I J ∞ (fun _ : M => y) := contMDiff_const
abbrev ConstantSmooth := @proposition_2_10_a

theorem proposition_2_10_b (I : ModelWithCorners ℝ E H) : ContMDiff I I ∞ (id : M → M) := contMDiff_id
abbrev IdentitySmooth := @proposition_2_10_b

theorem proposition_2_10_c (I : ModelWithCorners ℝ E H) (U : TopologicalSpace.Opens M) :
    ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
abbrev OpenInclusionSmooth := @proposition_2_10_c

theorem proposition_2_10_d {F : M → N} {G : N → P} (hF : ContMDiff I J ∞ F) (hG : ContMDiff J K ∞ G) :
    ContMDiff I K ∞ (G ∘ F) := hG.comp hF
abbrev SmoothComposition := @proposition_2_10_d

theorem exercise_2_11 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (U : TopologicalSpace.Opens M) (y : N) :
    ContMDiff I J ∞ (fun _ : M => y) ∧ ContMDiff I I ∞ (id : M → M) ∧
    ContMDiff I I ∞ (Subtype.val : U → M) :=
  ⟨proposition_2_10_a I J y, proposition_2_10_b I, proposition_2_10_c I U⟩
abbrev ThreeBasicSmoothMaps := @exercise_2_11

abbrev p056_l52 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N] :=
  Diffeomorph I J M N ∞
abbrev SmoothEquivalence := @p056_l52

theorem proposition_2_15_a (F : Diffeomorph I J M N ∞) (G : Diffeomorph J K N P ∞) :
    ∃ e : Diffeomorph I K M P ∞, ∀ p, e p = G (F p) := ⟨F.trans G, fun _ => rfl⟩
abbrev ComposeDiffeomorphisms := @proposition_2_15_a

theorem proposition_2_15_c (F : Diffeomorph I J M N ∞) :
    (∃ e : M ≃ₜ N, ∀ p, e p = F p) ∧ IsOpenMap F :=
  ⟨⟨F.toHomeomorph, fun _ => rfl⟩, F.toHomeomorph.isOpenMap⟩
abbrev DiffeomorphismOpen := @proposition_2_15_c

end Lee.IntroductionToSmoothManifolds.Chapter02
