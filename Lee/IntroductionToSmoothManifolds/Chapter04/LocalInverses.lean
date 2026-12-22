import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter04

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

abbrev p097_l10 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (F : M → N) :=
  IsLocalDiffeomorph I J ∞ F
abbrev LocalDiffeomorphism := @p097_l10

theorem proposition_4_6_a {F : M → N} {G : N → P} (hF : IsLocalDiffeomorph I J ∞ F)
    (hG : IsLocalDiffeomorph J K ∞ G) : IsLocalDiffeomorph I K ∞ (G ∘ F) :=
  fun p => IsLocalDiffeomorphAt.comp (K := K) (P := P) (hF p) (hG (F p))
abbrev LocalDiffeomorphismComposition := @proposition_4_6_a

theorem proposition_4_6_c {F : M → N} (h : IsLocalDiffeomorph I J ∞ F) :
    IsLocalHomeomorph F ∧ IsOpenMap F := ⟨h.isLocalHomeomorph, h.isOpenMap⟩
abbrev LocalDiffeomorphismOpen := @proposition_4_6_c

theorem proposition_4_6_e (F : Diffeomorph I J M N ∞) : IsLocalDiffeomorph I J ∞ F := F.isLocalDiffeomorph
abbrev DiffeomorphismIsLocal := @proposition_4_6_e

theorem proposition_4_6_f {F : M → N} (h : IsLocalDiffeomorph I J ∞ F) (hb : Function.Bijective F) :
    ∃ e : Diffeomorph I J M N ∞, ∀ p, e p = F p :=
  ⟨h.diffeomorphOfBijective hb, fun _ => rfl⟩
abbrev BijectiveLocalDiffeomorphism := @proposition_4_6_f

end Lee.IntroductionToSmoothManifolds.Chapter04
