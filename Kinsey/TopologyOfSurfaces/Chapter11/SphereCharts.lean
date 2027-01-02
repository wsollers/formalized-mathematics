import Kinsey.TopologyOfSurfaces.Chapter11.Windows
import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Stereographic projection as a smooth chart of the unit sphere defined on the
whole plane, with the size of a point read off from its height. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Set Filter Metric Module Topology
open scoped ContDiff Topology InnerProductSpace
noncomputable section

variable {n N : ℕ}

/-- A set covered by smooth charts defined on whole Euclidean spaces is a smooth
submanifold. -/
theorem smooth_of_windows {M : Set (Point N)} (cover : ∀ p : M, ∃ W : Window n M, p ∈ range W.map) :
    SmoothSubmanifold n M := by
  refine ⟨⟨inferInstance,fun p => ?_⟩,fun p hp => ?_⟩
  · obtain ⟨W,hW⟩ := cover p
    exact (Chapter04.p071_l04 p).mpr ⟨range W.map,W.opened.isOpen_range,hW,
      ⟨W.opened.isEmbedding.toHomeomorph.symm⟩⟩
  · obtain ⟨W,y,hy⟩ := cover ⟨p,hp⟩
    have em : IsEmbedding fun y => (W.map y).val := IsEmbedding.subtypeVal.comp W.opened.isEmbedding
    let g := em.toHomeomorph
    let b : Chapter04.Disc n ≃ₜ Point n := Homeomorph.unitBall.symm
    refine ⟨range fun y => (W.map y).val,?_,?_,fun x => (b.trans g) x,b.trans g,fun _ => rfl,
      fun x => ?_,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (W.map z).2
    · have near := W.opened.isOpen_range.mem_nhds ⟨y,hy⟩
      rw [nhds_subtype_eq_comap] at near
      obtain ⟨O,hO,sub⟩ := near
      filter_upwards [mem_nhdsWithin_of_mem_nhds hO,self_mem_nhdsWithin] with q hq qM
      obtain ⟨z,hz⟩ := sub (show (⟨q,qM⟩ : M) ∈ Subtype.val ⁻¹' O from hq)
      exact ⟨z,congrArg Subtype.val hz⟩
    · refine ⟨fun z => (W.map (OpenPartialHomeomorph.univUnitBall.symm z)).val,?_,
        Eventually.of_forall fun _ => rfl⟩
      exact ContDiffAt.comp (g := fun y => (W.map y).val) _ W.smooth.contDiffAt
        ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
          (isOpen_ball.mem_nhds x.property))
    · intro q
      obtain ⟨z,rfl⟩ := g.surjective q
      obtain ⟨G,hG,eG⟩ := W.back z
      refine ⟨OpenPartialHomeomorph.univUnitBall ∘ G,ContDiffAt.comp _
        (OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).contDiffAt hG,?_⟩
      have at' : g.symm (g z) = z := g.symm_apply_apply z
      have k : Tendsto g.symm (𝓝 (g z)) (𝓝 z) := by
        have := g.symm.continuous.tendsto (g z)
        rwa [at'] at this
      filter_upwards [k.eventually eG] with r hr
      have er : (W.map (g.symm r)).val = r.val := congrArg Subtype.val (g.apply_symm_apply r)
      change OpenPartialHomeomorph.univUnitBall (G r.val) =
        OpenPartialHomeomorph.univUnitBall (g.symm r)
      rw [← er,hr]

instance : Fact (finrank ℝ (Point 3) = 2+1) := ⟨by simp [Point,p013_l25]⟩

private def turnPlane (v : UnitTwoSphere) : (ℝ ∙ (v : Point 3))ᗮ ≃ₗᵢ[ℝ] Point 2 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere v)).repr

private lemma stereo_back (v : UnitTwoSphere) (y : Point 2) :
    ((stereographic' 2 v).symm y).val = stereoInvFunAux v.val ((turnPlane v).symm y).val := by
  rw [stereographic'_symm_apply,stereoInvFunAux_apply,smul_add]
  rfl

private lemma stereo_forth (v x : UnitTwoSphere) :
    stereographic' 2 v x = turnPlane v (stereoToFun v.val x.val) := rfl

/-- Stereographic projection from `v`, as a chart on the whole plane. -/
def stereo (v : UnitTwoSphere) : Window 2 (sphere (0 : Point 3) 1) where
  map := (stereographic' 2 v).symm
  opened := (stereographic' 2 v).symm.to_isOpenEmbedding (stereographic'_target v)
  smooth := by
    have : (fun y => ((stereographic' 2 v).symm y).val) =
        fun y => stereoInvFunAux v.val ((turnPlane v).symm y).val := funext (stereo_back v)
    rw [this]
    exact contDiff_stereoInvFunAux.comp
      ((ℝ ∙ (v : Point 3))ᗮ.subtypeL.contDiff.comp (turnPlane v).symm.contDiff)
  back y := by
    have left (z : Point 2) : stereographic' 2 v ((stereographic' 2 v).symm z) = z :=
      (stereographic' 2 v).right_inv (by rw [stereographic'_target]; trivial)
    refine ⟨fun x => turnPlane v (stereoToFun v.val x),?_,Eventually.of_forall left⟩
    refine ContDiffAt.comp _ (turnPlane v).contDiff.contDiffAt
      (contDiffOn_stereoToFun.contDiffAt (IsOpen.mem_nhds ?_ ?_))
    · exact isOpen_ne_fun (innerSL ℝ v.val).continuous continuous_const
    · have m := (stereographic' 2 v).map_target (x := y) (by rw [stereographic'_target]; trivial)
      rw [stereographic'_source] at m
      intro e
      exact m (((sphere_ext_iff v _).mpr e).symm)

lemma stereo_range (v : UnitTwoSphere) : range (stereo v).map = {v}ᶜ := by
  have := (stereographic' 2 v).symm.image_source_eq_target
  change (stereographic' 2 v).symm '' (stereographic' 2 v).target = (stereographic' 2 v).source at this
  rwa [stereographic'_target,stereographic'_source,image_univ] at this

/-- The height of a point over the plane, in terms of its distance from the origin there. -/
lemma stereo_height (v : UnitTwoSphere) (y : Point 2) :
    ⟪v.val,((stereo v).map y).val⟫_ℝ = (‖y‖^2-4)/(‖y‖^2+4) := by
  have e : ((stereo v).map y).val = _ := stereo_back v y
  have o : ⟪v.val,((turnPlane v).symm y).val⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((turnPlane v).symm y).2
  have s : ‖((turnPlane v).symm y).val‖ = ‖y‖ :=
    (Submodule.coe_norm _).symm.trans ((turnPlane v).symm.norm_map y)
  have one : ⟪v.val,v.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere v]; norm_num
  rw [e,stereoInvFunAux_apply,inner_smul_right,inner_add_right,inner_smul_right,inner_smul_right,
    o,s,one]
  ring

lemma stereo_zero (v : UnitTwoSphere) : (stereo v).map 0 = -v := by
  refine (sphere_ext_iff _ _).mpr ?_
  have := stereo_height v 0
  rw [norm_zero] at this
  rw [real_inner_comm]
  change ⟪-v.val,_⟫_ℝ = 1
  rw [inner_neg_left,this]
  norm_num

/-- The unit sphere is a smooth surface in space. -/
theorem sphere_smooth : SmoothSubmanifold 2 (sphere (0 : Point 3) 1) :=
  smooth_of_windows fun p => ⟨stereo (-p),0,(stereo_zero _).trans (neg_neg p)⟩

private lemma height_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a^2-4)/(a^2+4) ≤ (b^2-4)/(b^2+4) ↔ a ≤ b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    exact (sq_le_sq₀ ha hb).mp (by nlinarith)
  · intro h
    nlinarith [(sq_le_sq₀ ha hb).mpr h]

/-- A closed disc of the plane covers the part of the sphere up to some height. -/
lemma stereo_cap (v : UnitTwoSphere) {r : ℝ} (hr : 0 ≤ r) :
    (stereo v).map '' closedBall 0 r = {x | ⟪v.val,x.val⟫_ℝ ≤ (r^2-4)/(r^2+4)} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (stereo_height v y).le.trans ((height_le (norm_nonneg y) hr).mpr
      (mem_closedBall_zero_iff.mp hy))
  · intro hx
    have ne : x ∈ range (stereo v).map := by
      rw [stereo_range]
      rintro rfl
      have one : ⟪x.val,x.val⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere x]; norm_num
      have : (1:ℝ) ≤ (r^2-4)/(r^2+4) := one.symm.le.trans hx
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨y,rfl⟩ := ne
    exact ⟨y,mem_closedBall_zero_iff.mpr ((height_le (norm_nonneg y) hr).mp
      ((stereo_height v y).symm.le.trans hx)),rfl⟩

lemma stereo_circle (v : UnitTwoSphere) {r : ℝ} (hr : 0 ≤ r) :
    (stereo v).map '' sphere 0 r = {x | ⟪v.val,x.val⟫_ℝ = (r^2-4)/(r^2+4)} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have := stereo_height v y
    rwa [mem_sphere_zero_iff_norm.mp hy] at this
  · intro hx
    obtain ⟨y,hy,rfl⟩ := (stereo_cap v hr).ge (le_of_eq hx)
    refine ⟨y,mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hy) ?_),rfl⟩
    exact (height_le hr (norm_nonneg y)).mp (hx.symm.le.trans (stereo_height v y).le)

private lemma far_height {r : ℝ} (hr : 0 < r) :
    ((4/r)^2-4)/((4/r)^2+4) = -((r^2-4)/(r^2+4)) := by
  have : (4/r)^2+4 ≠ 0 := by positivity
  have : r^2+4 ≠ 0 := by positivity
  field_simp
  ring

/-- The circle of radius `r` about `v` in one projection is the circle of radius `4/r` in the
other. -/
lemma stereo_rim (v : UnitTwoSphere) {r : ℝ} (hr : 0 < r) :
    (stereo v).map '' sphere 0 (4/r) = (stereo (-v)).map '' sphere 0 r := by
  rw [stereo_circle v (by positivity),stereo_circle _ hr.le,far_height hr]
  ext x
  change ⟪v.val,x.val⟫_ℝ = -((r^2-4)/(r^2+4)) ↔ ⟪-v.val,x.val⟫_ℝ = (r^2-4)/(r^2+4)
  rw [inner_neg_left]
  exact neg_eq_iff_eq_neg.symm

/-- What is left of the sphere outside a small cap is a disc in the other projection. -/
lemma stereo_rest (v : UnitTwoSphere) {r : ℝ} (hr : 0 < r) :
    (stereo v).map '' closedBall 0 (4/r) = ((stereo (-v)).map '' ball 0 r)ᶜ := by
  rw [stereo_cap v (by positivity),far_height hr]
  have k : (stereo (-v)).map '' ball 0 r = {x | ⟪-v.val,x.val⟫_ℝ < (r^2-4)/(r^2+4)} := by
    rw [← closedBall_sdiff_sphere,image_sdiff (stereo (-v)).opened.injective,stereo_cap _ hr.le,
      stereo_circle _ hr.le]
    ext x
    exact (lt_iff_le_and_ne (a := ⟪-v.val,x.val⟫_ℝ)).symm
  rw [k]
  ext x
  change ⟪v.val,x.val⟫_ℝ ≤ -((r^2-4)/(r^2+4)) ↔ ¬ ⟪-v.val,x.val⟫_ℝ < (r^2-4)/(r^2+4)
  rw [inner_neg_left,not_lt,le_neg]

end
end Kinsey.TopologyOfSurfaces.Chapter11
