import Kinsey.TopologyOfSurfaces.Chapter04.CornerDisc
import Kinsey.TopologyOfSurfaces.Chapter10.HalfBall

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter02 Chapter03 Chapter07 Chapter10 Set Topology Metric
noncomputable section

namespace FreeSides

private lemma centered {X : Type} [TopologicalSpace X] {r : ℝ} (hr : 0 < r)
    {f : half 1 r → X} (hf : IsOpenEmbedding f) (z : half 1 r) (hz : z.val = 0) :
    BoundaryPoint 1 (f z) := by
  let e := hf.isEmbedding.toHomeomorph
  refine ⟨r,hr,range f,hf.isOpen_range,mem_range_self z,e.symm,?_⟩
  change (e.symm (e z)).val = 0
  rw [e.symm_apply_apply,hz]

-- Only a small half-disc needs to fit in the chosen sheet.
private lemma descend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (cover : IsLocalHomeomorph p) {x : X} (h : BoundaryPoint 1 x) :
    BoundaryPoint 1 (p x) := by
  obtain ⟨r,hr,U,hU,hx,e,center⟩ := h
  let f := (Subtype.val : U → X) ∘ e.symm
  have hf : IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  let z := e ⟨x,hx⟩
  have hz : f z = x := by simp [f,z]
  obtain ⟨g,hg,rfl⟩ := cover x
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp (g.open_source.preimage hf.continuous) z
    (by rw [mem_preimage,hz]; exact hg)
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  let j : half 1 d → half 1 r := fun u =>
    ⟨u.val,u.property.1.trans_le (min_le_left _ _),u.property.2⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have oj : IsOpenMap j := by
    intro S op
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp op
    have eq : j '' ((Subtype.val : half 1 d → Point 2) ⁻¹' W) =
        {v : half 1 r | ‖v.val‖ < d} ∩ Subtype.val ⁻¹' W := by
      ext v
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u.property.1,hu⟩
      · rintro ⟨hv,hw'⟩
        exact ⟨⟨v.val,hv,v.property.2⟩,hw',rfl⟩
    rw [eq]
    exact (isOpen_lt continuous_subtype_val.norm continuous_const).inter
      (hw.preimage continuous_subtype_val)
  have sheet (u) : f (j u) ∈ g.source := by
    apply sub
    rw [mem_ball,Subtype.dist_eq,show z.val = 0 from center,dist_zero_right]
    exact u.property.1.trans_le (min_le_right _ _)
  have emb : IsOpenEmbedding (g ∘ f ∘ j) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact cover.continuous.comp (hf.continuous.comp cj)
    · intro u v eq
      have same : j u = j v := hf.injective (g.injOn (sheet u) (sheet v) eq)
      exact Subtype.ext (congrArg (fun w : half 1 r => w.val) same)
    · exact cover.isOpenMap.comp (hf.isOpenMap.comp oj)
  let u : half 1 d := ⟨z.val,by rw [show z.val = 0 from center,norm_zero]; exact hd,z.property.2⟩
  have eq : (g ∘ f ∘ j) u = g x := congrArg g hz
  exact eq ▸ centered hd emb u center

-- Wrap the horizontal coordinate and leave the other one in [0,1].
-- Relative openness is essential when the second coordinate is zero.
private lemma patch (a b r : ℝ) (small : r < 1/2) (D : Set (Point 2))
    (shape : ∀ v, v ∈ D ↔ ‖v‖ < r ∧ b + v 1 ∈ Icc (0:ℝ) 1) :
    ∃ f : D → Cylinder, IsOpenEmbedding f ∧
      ∀ v : D, (f v).1 = Wrap (a + v.val 0) ∧ (f v).2.val = b + v.val 1 := by
  let F (v : Point 2) := (Wrap (a + v 0),b + v 1)
  have op : IsOpenMap F :=
    (figure_3_7.1.prodMap (Homeomorph.refl ℝ).isOpenMap).comp
      ((Homeomorph.addLeft (a,b)).isOpenMap.comp planePair.isOpenMap)
  let f : D → Cylinder := fun v => (Wrap (a + v.val 0),⟨b + v.val 1,((shape _).mp v.property).2⟩)
  let inc (p : Cylinder) := (p.1,p.2.val)
  have ci : Continuous inc := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have cf : Continuous f := by
    have x : Continuous (fun v : D => a + v.val 0) := by fun_prop
    have y : Continuous (fun v : D => b + v.val 1) := by fun_prop
    exact (figure_3_7.2.continuous.comp x).prodMk (y.subtype_mk _)
  have inj : Function.Injective f := by
    intro u v eq
    have narrow (w : D) : |w.val 0| < 1/2 :=
      (Seam.bound ((shape _).mp w.property).1.le 0).trans_lt small
    have h₀ := Seam.smallTurn (c := a) (narrow u) (narrow v) (congrArg Prod.fst eq)
    have h₁ : b + u.val 1 = b + v.val 1 := congrArg (fun p : Cylinder => p.2.val) eq
    exact Subtype.ext (planePair.injective (Prod.ext h₀ (add_left_cancel h₁)))
  refine ⟨f,.of_continuous_injective_isOpenMap cf inj ?_,fun _ => ⟨rfl,rfl⟩⟩
  intro S hS
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hS
  have eq : f '' ((Subtype.val : D → Point 2) ⁻¹' W) =
      inc ⁻¹' (F '' (ball 0 r ∩ W)) := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.val,⟨mem_ball_zero_iff.mpr ((shape _).mp v.property).1,hv⟩,rfl⟩
    · rintro ⟨v,⟨h,hv⟩,ev⟩
      have h₂ : b + v 1 = p.2.val := congrArg Prod.snd ev
      have mem := (shape v).mpr ⟨mem_ball_zero_iff.mp h,by rw [h₂]; exact p.2.property⟩
      have h₁ : Wrap (a + v 0) = p.1 := congrArg Prod.fst ev
      exact ⟨⟨v,mem⟩,hv,Prod.ext h₁ (Subtype.ext h₂)⟩
  rw [eq]
  exact (op _ (isOpen_ball.inter hw)).preimage ci

private lemma lower (z : Circle) : BoundaryPoint 1 (z,(0 : unitInterval)) := by
  obtain ⟨a,rfl⟩ := loop_surj z
  have shape (v : Point 2) : v ∈ half 1 (1/4) ↔
      ‖v‖ < 1/4 ∧ (0:ℝ) + v 1 ∈ Icc (0:ℝ) 1 := by
    rw [zero_add]
    constructor
    · intro h
      exact ⟨h.1,h.2,(le_abs_self _).trans ((Seam.bound h.1.le 1).trans (by norm_num))⟩
    exact fun h => ⟨h.1,h.2.1⟩
  obtain ⟨f,hf,formula⟩ := patch a.val 0 (1/4) (by norm_num) _ shape
  let o : half 1 (1/4) := ⟨0,by norm_num [half]⟩
  have center : f o = (loopMap a,0) := by
    obtain ⟨h₁,h₂⟩ := formula o
    exact Prod.ext (by simpa [o,loopMap] using h₁) (Subtype.ext (by simpa [o] using h₂))
  exact center ▸ centered (by norm_num) hf o rfl

private lemma upper (z : Circle) : BoundaryPoint 1 (z,(1 : unitInterval)) := by
  let flip : Cylinder ≃ₜ Cylinder :=
    { toFun := fun p => (p.1,unitInterval.symm p.2)
      invFun := fun p => (p.1,unitInterval.symm p.2)
      left_inv := fun p => Prod.ext rfl (unitInterval.symm_symm p.2)
      right_inv := fun p => Prod.ext rfl (unitInterval.symm_symm p.2)
      continuous_toFun := continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd) }
  have h := descend flip.isOpenEmbedding.isLocalHomeomorph (lower z)
  change BoundaryPoint 1 (z,unitInterval.symm 0) at h
  rwa [unitInterval.symm_zero] at h

private lemma middle (z : Circle) (t : unitInterval) (lo : t ≠ 0) (hi : t ≠ 1) :
    RoundAt 2 (z,t) := by
  obtain ⟨a,rfl⟩ := loop_surj z
  have ht : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => lo (Subtype.ext h.symm))
  have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => hi (Subtype.ext h))
  let r := min (1/4) (min t.val (1-t.val))
  have hr : 0 < r := lt_min (by norm_num) (lt_min ht (sub_pos.mpr ht'))
  have shape (v : Point 2) : v ∈ ball 0 r ↔ ‖v‖ < r ∧ t.val + v 1 ∈ Icc (0:ℝ) 1 := by
    rw [mem_ball_zero_iff]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    have hh : |v 1| ≤ min t.val (1-t.val) := (Seam.bound h.le 1).trans (min_le_right _ _)
    obtain ⟨a₁,a₂⟩ := le_min_iff.mp hh
    exact ⟨by linarith [(abs_le.mp a₁).1],by linarith [(abs_le.mp a₂).2]⟩
  obtain ⟨f,hf,formula⟩ := patch a.val t.val r
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) _ shape
  let o : ↥(ball (0 : Point 2) r) := ⟨0,mem_ball_self hr⟩
  obtain ⟨h₁,h₂⟩ := formula o
  refine ⟨range f,hf.isOpen_range,⟨o,Prod.ext (by simpa [o,loopMap] using h₁)
    (Subtype.ext (by simpa [o] using h₂))⟩,⟨?_⟩⟩
  exact hf.isEmbedding.toHomeomorph.symm.trans
    (OpenPartialHomeomorph.unitBallBall (E := Point 2) 0 r hr).toHomeomorphSourceTarget.symm

private lemma cylinderCharts (p : Cylinder) :
    RoundAt 2 p ∨ (BoundaryPoint 1 p ∧ (p.2 = 0 ∨ p.2 = 1)) := by
  obtain ⟨z,t⟩ := p
  by_cases lo : t = 0
  · subst t; exact .inr ⟨lower z,.inl rfl⟩
  by_cases hi : t = 1
  · subst t; exact .inr ⟨upper z,.inr rfl⟩
  exact .inl (middle z t lo hi)

theorem figure_4_20_cylinder :
    LocalManifoldWithBoundary 1 Cylinder ∧ ¬ Surface Cylinder ∧
    {x : Cylinder | BoundaryPoint 1 x} = cylinderMap '' {p | p.2 = 0 ∨ p.2 = 1} := by
  refine ⟨chartAlternatives (fun p => (cylinderCharts p).imp_right And.left),
    fun h => boundary_not_round (lower 1) (h.2 _),?_⟩
  ext p
  constructor
  · intro hx
    have edge := ((cylinderCharts p).resolve_left (boundary_not_round hx)).2
    obtain ⟨s,hs⟩ := loop_surj p.1
    exact ⟨(s,p.2),edge,Prod.ext hs rfl⟩
  rintro ⟨⟨s,t⟩,ht,rfl⟩
  change t = 0 ∨ t = 1 at ht
  rcases ht with rfl|rfl
  exacts [lower _,upper _]
abbrev CylinderIntrinsicBoundary := figure_4_20_cylinder

theorem figure_4_20_band :
    LocalManifoldWithBoundary 1 MobiusBand ∧ ¬ Surface MobiusBand ∧
    {x : MobiusBand | BoundaryPoint 1 x} = range freeEdge := by
  have cover := example_7_18.1.isLocalHomeomorph
  have top (z : Circle) : bandCover (z,1) = freeEdge z := by
    apply Subtype.ext
    norm_num [bandCover,unroll,Chapter03.height,freeEdge,band,foldBand]
  have edge (z : Circle) : BoundaryPoint 1 (freeEdge z) := by
    rw [← top]
    exact descend cover (upper z)
  refine ⟨chartAlternatives ?_,fun h => boundary_not_round (edge 1) (h.2 _),?_⟩
  · intro y
    obtain ⟨p,rfl⟩ := example_7_18.2.1 y
    exact (cylinderCharts p).imp (round_image cover p 2).mpr (fun h => descend cover h.1)
  ext y
  constructor
  · intro hy
    obtain ⟨⟨z,t⟩,rfl⟩ := example_7_18.2.1 y
    have no := mt (round_image cover (z,t) 2).mpr (boundary_not_round hy)
    have ht : t = 0 ∨ t = 1 := ((cylinderCharts _).resolve_left no).2
    rcases ht with rfl|rfl
    · refine ⟨-z,Subtype.ext (Prod.ext ((double_fiber (-z) z).mpr (.inr rfl)) ?_)⟩
      norm_num [freeEdge,band,foldBand,bandCover,unroll,Chapter03.height]
    · exact ⟨z,(top z).symm⟩
  rintro ⟨z,rfl⟩
  exact edge z
abbrev MobiusIntrinsicBoundary := figure_4_20_band

end FreeSides
end
end Kinsey.TopologyOfSurfaces.Chapter04
