import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter03

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace E X] [ChartedSpace F Y] [ChartedSpace G Z]
  {I : ModelWithCorners ℝ E E} {J : ModelWithCorners ℝ F F} {K : ModelWithCorners ℝ G G}

abbrev p058_l05 (I : ModelWithCorners ℝ E E) (X : Type*) [TopologicalSpace X] [ChartedSpace E X] :=
  TangentBundle I X
abbrev TotalTangentSpace := @p058_l05

abbrev p059_l03 (I : ModelWithCorners ℝ E E) (J : ModelWithCorners ℝ F F) (f : X → Y) :=
  tangentMap I J f
abbrev TangentLift := @p059_l03

theorem p059_l08 (J : ModelWithCorners ℝ F F) (f : X → Y) (v : TangentBundle I X) :
    (tangentMap I J f v).proj = f v.proj := rfl
abbrev TangentProjection := @p059_l08

theorem p059_l15_id (I : ModelWithCorners ℝ E E) : tangentMap I I (id : X → X) = id := tangentMap_id
abbrev TangentIdentity := @p059_l15_id

theorem p059_l15_comp {f : X → Y} {g : Y → Z} (hf : MDifferentiable I J f) (hg : MDifferentiable J K g) :
    tangentMap I K (g ∘ f) = tangentMap J K g ∘ tangentMap I J f := tangentMap_comp hg hf
abbrev TangentComposition := @p059_l15_comp

theorem proposition_5_2_fiber (i : E →ₗ[ℝ] F) (r : F →ₗ[ℝ] E) (h : Function.LeftInverse r i) :
    Function.Surjective r := h.surjective
abbrev RetractionSurjective := @proposition_5_2_fiber

end Lang.IntroductionToDifferentiableManifolds.Chapter03
