import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter07

open scoped Manifold ContDiff

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G]

abbrev p169_l04 (I : ModelWithCorners ℝ E H) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] := LieGroup I ∞ G
abbrev SmoothGroup := @p169_l04

theorem p169_l09 (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] : IsTopologicalGroup G :=
  topologicalGroup_of_lieGroup I ∞
abbrev LieGroupIsTopological := @p169_l09

theorem proposition_7_1 [IsManifold I ∞ G]
    (h : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2⁻¹)) : LieGroup I ∞ G := by
  have hi : ContMDiff I I ∞ (fun g : G => g⁻¹) := by
    have hc : ContMDiff I I ∞ (fun _ : G => (1 : G)) := contMDiff_const
    simpa only [Function.comp_def, one_mul, id_eq] using h.comp (hc.prodMk contMDiff_id)
  have hm : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2) := by
    have h₁ : ContMDiff (I.prod I) I ∞ (@Prod.fst G G) := contMDiff_fst
    have h₂ : ContMDiff (I.prod I) I ∞ (@Prod.snd G G) := contMDiff_snd
    simpa only [Function.comp_def, inv_inv] using h.comp (h₁.prodMk (hi.comp h₂))
  exact { toIsManifold := inferInstance, contMDiff_mul := hm, contMDiff_inv := hi }
abbrev SmoothDivisionCriterion := @proposition_7_1

abbrev p169_l23 (g : G) := fun h => g * h
abbrev LeftTranslation := @p169_l23

theorem p169_l27 (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (g : G) :
    ContMDiff I I ∞ (p169_l23 g) :=
  (contMDiff_const : ContMDiff I I ∞ (fun _ : G => g)).mul contMDiff_id
abbrev LeftTranslationSmooth := @p169_l27

end Lee.IntroductionToSmoothManifolds.Chapter07
