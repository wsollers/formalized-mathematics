import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter10

open scoped Manifold ContDiff

variable {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]

theorem p274_l21 (s : M → M × V) (hs : Continuous s) (hπ : ∀ p, (s p).1 = p) :
    ∃! f : M → V, Continuous f ∧ ∀ p, s p = (p, f p) := by
  refine ⟨fun p => (s p).2, ⟨hs.snd, fun p => Prod.ext (hπ p) rfl⟩, ?_⟩
  intro g hg
  funext p
  exact (congrArg Prod.snd (hg.2 p)).symm
abbrev ProductSectionCorrespondence := @p274_l21

theorem p274_l23 (f : M → V) (hf : Continuous f) :
    Continuous (fun p => (p, f p)) ∧ ∀ p, (p, f p).1 = p :=
  ⟨continuous_id.prodMk hf, fun _ => rfl⟩
abbrev ProductGraphSection := @p274_l23

theorem p274_l28 {E H W B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H] [ChartedSpace H M]
    [TopologicalSpace B] [ChartedSpace B V] (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ W B)
    (f : M → V) : ContMDiff I (I.prod J) ∞ (fun p => (p, f p)) ↔ ContMDiff I J ∞ f :=
  ⟨fun h => h.snd, fun h => contMDiff_id.prodMk h⟩
abbrev SmoothProductSection := @p274_l28

end Lee.IntroductionToSmoothManifolds.Chapter10
