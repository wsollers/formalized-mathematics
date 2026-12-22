import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter02

open scoped ContDiff

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem atlas_1 [ChartedSpace E X] :
    (∀ x : X, IsOpen (chartAt E x).source) ∧ (⋃ x : X, (chartAt E x).source) = Set.univ :=
  ⟨fun x => (chartAt E x).open_source,
   Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr ⟨x, mem_chart_source E x⟩⟩
abbrev PreferredChartsCover := @atlas_1

theorem p034_l01 [ChartedSpace E X] (x : X) :
    chartAt E x ∈ atlas E X ∧ x ∈ (chartAt E x).source :=
  ⟨chart_mem_atlas E x, mem_chart_source E x⟩
abbrev PreferredChart := @p034_l01

abbrev p035_l17 [ChartedSpace E X] [ChartedSpace F Y] (I : ModelWithCorners ℝ E E)
    (J : ModelWithCorners ℝ F F) (p : ℕ∞ω) (f : X → Y) := ContMDiff I J p f
abbrev ManifoldMorphism := @p035_l17

theorem p035_l27 [ChartedSpace E X] [ChartedSpace F Y] [ChartedSpace G Z]
    {I : ModelWithCorners ℝ E E} {J : ModelWithCorners ℝ F F} {K : ModelWithCorners ℝ G G}
    {p : ℕ∞ω} {f : X → Y} {g : Y → Z} (hf : ContMDiff I J p f) (hg : ContMDiff J K p g) :
    ContMDiff I K p (g ∘ f) := hg.comp hf
abbrev ComposeMorphisms := @p035_l27

theorem p035_l29 [ChartedSpace E X] (I : ModelWithCorners ℝ E E) (p : ℕ∞ω) :
    ContMDiff I I p (id : X → X) := contMDiff_id
abbrev IdentityMorphism := @p035_l29

theorem lemma_2_1 {U : Set E} {V : Set F} {a : F} (ha : a ∈ V) {p : ℕ∞ω}
    {g : E × F → G × H} (hg : ContDiffOn ℝ p g (U ×ˢ V)) :
    ContDiffOn ℝ p (fun x => (g (x, a)).1) U := by
  have h : ContDiffOn ℝ p (fun x : E => (x, a)) U := contDiffOn_id.prodMk contDiffOn_const
  exact (hg.comp h fun _ hx => ⟨hx, ha⟩).fst
abbrev RegularSlice := @lemma_2_1

abbrev p044_l10 (X : Type*) [TopologicalSpace X] := T2Space X ∧ ParacompactSpace X
abbrev HausdorffParacompact := @p044_l10

theorem proposition_3_1 [T2Space X] [ParacompactSpace X] {ι : Type*} (u : ι → Set X)
    (ho : ∀ i, IsOpen (u i)) (hc : (⋃ i, u i) = Set.univ) :
    ∃ v : ι → Set X, (∀ i, IsOpen (v i)) ∧ (⋃ i, v i) = Set.univ ∧
      LocallyFinite v ∧ ∀ i, v i ⊆ u i := precise_refinement u ho hc
abbrev PreciseOpenRefinement := @proposition_3_1

theorem proposition_3_2_normal [T2Space X] [ParacompactSpace X] : NormalSpace X := inferInstance
abbrev ParacompactNormal := @proposition_3_2_normal

end Lang.IntroductionToDifferentiableManifolds.Chapter02
