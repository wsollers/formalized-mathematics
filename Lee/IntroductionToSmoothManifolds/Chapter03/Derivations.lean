import Mathlib.Geometry.Manifold.DerivationBundle

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter03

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
open scoped Derivation

abbrev p072_l69 (I : ModelWithCorners ℝ E H) (p : M) := PointDerivation I p
abbrev TangentDerivation := @p072_l69

theorem lemma_3_4_b {p : M} (v : PointDerivation I p) (f g : C^∞⟮I, M; ℝ⟯⟨p⟩)
    (hf : f p = 0) (hg : g p = 0) : v (f * g) = 0 := by
  rw [Derivation.leibniz, PointedContMDiffMap.smul_def, PointedContMDiffMap.smul_def,
    hf, hg, zero_mul, zero_mul, add_zero]
abbrev VanishOnProduct := @lemma_3_4_b

abbrev p073_l12 (F : C^∞⟮I, M; J, N⟯) (x : M) := fdifferential F x
abbrev Differential := @p073_l12

theorem proposition_3_6_a (F : C^∞⟮I, M; J, N⟯) (p : M) (u v : PointDerivation I p) (a b : ℝ) :
    𝒅 F p (a • u + b • v) = a • 𝒅 F p u + b • 𝒅 F p v := by
  rw [map_add, map_smul, map_smul]
abbrev DifferentialLinear := @proposition_3_6_a

theorem proposition_3_6_b (F : C^∞⟮I, M; J, N⟯) (G : C^∞⟮J, N; K, P⟯) (x : M) :
    𝒅 (G.comp F) x = (𝒅 G (F x)).comp (𝒅 F x) := fdifferential_comp G F x
abbrev DifferentialChainRule := @proposition_3_6_b

theorem proposition_3_6_c (I : ModelWithCorners ℝ E H) (x : M) :
    𝒅 (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) x = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Derivation.ext
  intro f
  rfl
abbrev DifferentialIdentity := @proposition_3_6_c

end Lee.IntroductionToSmoothManifolds.Chapter03
