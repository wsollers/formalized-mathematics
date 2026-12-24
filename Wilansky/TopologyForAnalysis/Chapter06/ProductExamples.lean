import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Filter Metric Function

theorem p119_l34 : Prod.fst '' diagonal ℝ = univ ∧ Prod.snd '' diagonal ℝ = univ ∧
    interior (diagonal ℝ) = ∅ := by
  refine ⟨eq_univ_of_forall fun x => ⟨(x,x),rfl,rfl⟩,
    eq_univ_of_forall fun x => ⟨(x,x),rfl,rfl⟩,eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨x,y⟩ inside
  have same : x = y := show (x,y) ∈ diagonal ℝ from interior_subset inside
  subst y
  have isolated : IsOpen ({x} : Set ℝ) := by
    have opened := (isOpen_interior (s := diagonal ℝ)).preimage
      (show Continuous fun t : ℝ => (t,x) from continuous_id.prodMk continuous_const)
    convert opened using 1
    ext t
    constructor
    · rintro (rfl : t = x); exact inside
    · exact fun h => show (t,x) ∈ diagonal ℝ from interior_subset h
  exact not_isOpen_singleton x isolated
abbrev DiagonalProjectsButHasEmptyInterior := p119_l34

theorem problem_6_4_5 : ¬ IsOpen (diagonal ℝ) ∧ IsOpen (Prod.fst '' diagonal ℝ) ∧
    IsOpen (Prod.snd '' diagonal ℝ) := by
  rw [p119_l34.1,p119_l34.2.1]
  exact ⟨fun opened => (show (diagonal ℝ).Nonempty from ⟨(0,0),rfl⟩).ne_empty
    (opened.interior_eq.symm.trans p119_l34.2.2),isOpen_univ,isOpen_univ⟩
abbrev OpenProjectionsDoNotDetectOpenness := problem_6_4_5

def hyperbola := {p : ℝ × ℝ | p.1 * p.2 = 1}
theorem p121_l13 : IsClosed hyperbola ∧ Prod.fst '' hyperbola = ({0} : Set ℝ)ᶜ := by
  refine ⟨isClosed_eq (continuous_fst.mul continuous_snd) continuous_const,?_⟩
  ext x
  constructor
  · rintro ⟨⟨x,y⟩,member,rfl⟩
    change x * y = 1 at member
    exact left_ne_zero_of_mul_eq_one member
  intro nonzero
  exact ⟨(x,x⁻¹),mul_inv_cancel₀ nonzero,rfl⟩
abbrev HyperbolaProjectsToPuncturedLine := p121_l13
theorem problem_6_4_4 : ¬ IsClosedMap (Prod.fst : ℝ × ℝ → ℝ) := by
  intro closed
  have image := closed _ p121_l13.1
  rw [p121_l13.2] at image
  exact not_isOpen_singleton 0 (isClosed_compl_iff.mp image)
abbrev ProjectionNeedNotBeClosed := problem_6_4_4

theorem example_6_4_5_a : ¬ IsOpenMap (fun z : ℂ => (‖z‖ : ℂ)) := by
  intro opened
  have image := opened univ isOpen_univ
  have member : (0 : ℂ) ∈ (fun z : ℂ => (‖z‖ : ℂ)) '' univ := ⟨0,trivial,by simp⟩
  obtain ⟨r,positive,inside⟩ := Metric.isOpen_iff.mp image _ member
  obtain ⟨z,_,same⟩ := inside (show (-(r / 2) : ℂ) ∈ ball 0 r by
    rw [mem_ball,dist_zero_right,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos positive]; norm_num; linarith)
  have realPart := congrArg Complex.re same
  simp at realPart
  linarith [norm_nonneg z]
abbrev ComplexValuedModulusNotOpen := example_6_4_5_a

theorem example_6_4_5_b : IsOpenMap (fun z : ℂ =>
    (⟨‖z‖,norm_nonneg z⟩ : Ici (0:ℝ))) := by
  apply isOpenMap_iff_nhds_le.mpr
  intro z V near
  obtain ⟨u,unit,ray⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) * u = z := by
    by_cases zero : z = 0
    · exact ⟨1,norm_one,by simp [zero]⟩
    have positive := norm_pos_iff.mpr zero
    refine ⟨z / ‖z‖,?_,mul_div_cancel₀ _ (by exact_mod_cast positive.ne')⟩
    simp [norm_div,abs_of_pos positive,positive.ne']
  let sectionMap : Ici (0:ℝ) → ℂ := fun r => (r.val : ℂ) * u
  have continuous : Continuous sectionMap := by unfold sectionMap; fun_prop
  have lift : sectionMap ⁻¹' ((fun z : ℂ => (⟨‖z‖,norm_nonneg z⟩ : Ici (0:ℝ))) ⁻¹' V) ∈
      𝓝 (⟨‖z‖,norm_nonneg z⟩ : Ici (0:ℝ)) :=
    continuous.continuousAt (by change _ ∈ 𝓝 ((‖z‖ : ℂ) * u); rwa [ray])
  apply mem_of_superset lift
  intro r member
  have nonnegative : 0 ≤ r.val := r.property
  have same : (⟨‖sectionMap r‖,norm_nonneg _⟩ : Ici (0:ℝ)) = r :=
    Subtype.ext (by simp [sectionMap,norm_mul,unit,abs_of_nonneg nonnegative])
  exact same ▸ (show (⟨‖sectionMap r‖,norm_nonneg _⟩ : Ici (0:ℝ)) ∈ V from member)
abbrev RayValuedModulusOpen := example_6_4_5_b

theorem example_6_4_6 {f : ℂ → ℂ} (opened : IsOpenMap f) {S : Set ℂ} {z : ℂ}
    (member : z ∈ S) (maximal : ∀ w ∈ S, ‖f w‖ ≤ ‖f z‖) : z ∈ frontier S := by
  refine ⟨subset_closure member,fun inside => ?_⟩
  have near := (opened _ isOpen_interior).mem_nhds (mem_image_of_mem f inside)
  have contained : f '' interior S ⊆ closedBall 0 ‖f z‖ := by
    rintro _ ⟨w,hw,rfl⟩
    simpa using maximal w (interior_subset hw)
  have bad := mem_interior_iff_mem_nhds.mpr (mem_of_superset near contained)
  rw [interior_closedBall',mem_ball,dist_zero_right] at bad
  exact lt_irrefl _ bad
abbrev OpenMapMaximumModulus := @example_6_4_6
theorem problem_6_4_104 {f : ℂ → ℂ} {region : Set ℂ}
    (analytic : AnalyticOnNhd ℂ f region) (connected : IsPreconnected region)
    (varies : ¬ ∃ c, ∀ z ∈ region, f z = c) :
    ∀ U ⊆ region, IsOpen U → IsOpen (f '' U) :=
  (analytic.is_constant_or_isOpen connected).resolve_left varies
abbrev NonconstantAnalyticFunctionOpen := @problem_6_4_104
theorem problem_6_4_104_b {f : ℂ → ℂ} {region : Set ℂ}
    (analytic : AnalyticOnNhd ℂ f region) (connected : IsPreconnected region)
    (varies : ¬ ∃ c, ∀ z ∈ region, f z = c) {S : Set ℂ} (inside : S ⊆ region)
    {z : ℂ} (member : z ∈ S) (maximal : ∀ w ∈ S, ‖f w‖ ≤ ‖f z‖) :
    z ∈ frontier S := by
  refine ⟨subset_closure member,fun inner => ?_⟩
  have opened := problem_6_4_104 analytic connected varies (interior S)
    (interior_subset.trans inside) isOpen_interior
  have contained : f '' interior S ⊆ closedBall 0 ‖f z‖ := by
    rintro _ ⟨w,hw,rfl⟩
    simpa using maximal w (interior_subset hw)
  have bad := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (opened.mem_nhds (mem_image_of_mem f inner)) contained)
  rw [interior_closedBall',mem_ball,dist_zero_right] at bad
  exact lt_irrefl _ bad
abbrev AnalyticMaximumModulusBoundary := @problem_6_4_104_b
theorem problem_6_4_105 {f : ℂ → ℂ} (opened : IsOpenMap f) {S : Set ℂ} {z : ℂ}
    (member : z ∈ S) (minimal : ∀ w ∈ S, ‖f z‖ ≤ ‖f w‖) :
    z ∈ frontier S ∨ f z = 0 := by
  by_cases zero : f z = 0
  · exact .inr zero
  refine .inl ⟨subset_closure member,fun inside => ?_⟩
  have limit : f z ∈ closure (ball 0 ‖f z‖) := by
    rw [closure_ball _ (norm_ne_zero_iff.mpr zero)]; simp
  obtain ⟨_,⟨w,hw,rfl⟩,less⟩ := mem_closure_iff_nhds.mp limit _
    ((opened _ isOpen_interior).mem_nhds (mem_image_of_mem f inside))
  exact (minimal w (interior_subset hw)).not_gt (by simpa using less)
abbrev OpenMapMinimumModulus := @problem_6_4_105

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
def problem_6_4_106_def (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] :=
  ∃ e : (X ⊕ Y) ≃ Z, IsOpenEmbedding (e ∘ Sum.inl) ∧ IsOpenEmbedding (e ∘ Sum.inr)
abbrev FreeUnion := problem_6_4_106_def
theorem freeUnionModel (model : FreeUnion X Y Z) : Nonempty ((X ⊕ Y) ≃ₜ Z) := by
  obtain ⟨e,left,right⟩ := model
  have continuous : Continuous e := continuous_sum_dom.mpr ⟨left.continuous,right.continuous⟩
  have opened : IsOpenMap e := isOpenMap_sum.mpr ⟨left.isOpenMap,right.isOpenMap⟩
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨opened.isQuotientMap continuous e.surjective,e.injective⟩).homeomorph _⟩
theorem problem_6_4_106 (first : FreeUnion X Y Z) (second : FreeUnion X Y W) :
    Nonempty (Z ≃ₜ W) := by
  obtain ⟨left⟩ := freeUnionModel first
  obtain ⟨right⟩ := freeUnionModel second
  exact ⟨left.symm.trans right⟩
abbrev FreeUnionUnique := @problem_6_4_106
theorem problem_6_4_107 : ¬ @Chapter05.Homeomorphic Bool Bool ⊥ ⊤ := by
  rintro ⟨e⟩
  let bijection := @Homeomorph.toEquiv Bool Bool ⊥ ⊤ e
  have opened : IsOpen[⊤] (bijection '' {true}) :=
    @Homeomorph.isOpenMap Bool Bool ⊥ ⊤ e {true} (by trivial)
  rw [image_singleton] at opened
  rcases (TopologicalSpace.isOpen_top_iff _).mp opened with empty | full
  · exact (singleton_nonempty _).ne_empty empty
  · have hit : bijection false ∈ ({bijection true} : Set Bool) := by rw [full]; trivial
    exact Bool.false_ne_true (bijection.injective (mem_singleton_iff.mp hit))
abbrev TwoSingletonPiecesDoNotDetermineTopology := problem_6_4_107
theorem problem_6_4_108 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    FreeUnion X Y (X ⊕ Y) := ⟨Equiv.refl _,IsOpenEmbedding.inl,IsOpenEmbedding.inr⟩
abbrev SumIsFreeUnion := problem_6_4_108

end Wilansky.TopologyForAnalysis.Chapter06
