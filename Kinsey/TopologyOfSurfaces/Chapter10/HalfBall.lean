import Kinsey.TopologyOfSurfaces.Chapter10.Rooms
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter02 Chapter04 Set Metric
noncomputable section

private abbrev E := Point 3
private def height : E →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 2)
private def capBody := closedBall (0 : E) 1 ∩ {x | 0 ≤ height x}
private def axis (r : ℝ) : E := EuclideanSpace.single (Fin.last 2) r

private lemma axis_height (r : ℝ) : height (axis r) = r := by
  change (PiLp.single 2 (Fin.last 2) r : E) (Fin.last 2) = r
  exact PiLp.single_eq_same _ _ _

private lemma axis_norm (r : ℝ) : ‖axis r‖ = |r| := by
  unfold axis EuclideanSpace.single
  rw [PiLp.norm_single,Real.norm_eq_abs]

private lemma capModel : ∃ e : E ≃ₜ E, e '' capBody = closedBall 0 1 ∧
    e '' interior capBody = ball 0 1 ∧ ‖e 0‖ = 1 := by
  have hc : Convex ℝ capBody := (convex_closedBall _ _).inter
    (convex_halfSpace_ge height.toLinearMap.isLinear 0)
  have hk : IsClosed capBody :=
    isClosed_closedBall.inter (isClosed_le continuous_const height.continuous)
  have hi : (interior capBody).Nonempty := by
    let U := ball (0:E) 1 ∩ {x | 0 < height x}
    have openU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const height.continuous)
    have sub : U ⊆ capBody := by
      intro x inside
      have abovePlane : 0 < height x := inside.2
      exact ⟨ball_subset_closedBall inside.1,abovePlane.le⟩
    refine ⟨axis (1/2),interior_maximal sub openU ?_⟩
    change axis (1/2) ∈ ball (0:E) 1 ∧ 0 < height (axis (1/2))
    norm_num [mem_ball,axis_norm,axis_height]
  have face : (0:E) ∈ frontier capBody := by
    apply (mem_frontier_iff_notMem_interior (show (0:E) ∈ capBody by
      simp [capBody,mem_closedBall])).mpr
    intro h
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have m : axis (-r/2) ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right,axis_norm,abs_lt]
      constructor <;> linarith
    have a : 0 ≤ height (axis (-r/2)) := (hs m).2
    rw [axis_height] at a
    linarith
  obtain ⟨e,inside,body,rim⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hi (isBounded_closedBall.subset inter_subset_left)
  rw [hk.closure_eq] at body
  refine ⟨e,body,inside,mem_sphere_zero_iff_norm.mp ?_⟩
  rw [← rim]
  exact mem_image_of_mem _ face

/-- Rotate the flat patch to cover any prescribed rim point. Interior
points belong to the same patch without rotating. -/
private lemma place (x : Solid 3) : ∃ g : E ≃ₜ E,
    g '' capBody = closedBall 0 1 ∧ ‖g.symm x.val‖ < 1 := by
  obtain ⟨e,body,inside,rim⟩ := capModel
  rcases (bound x).lt_or_eq with hx|hx
  · have m : x.val ∈ e '' interior capBody := by
      rw [inside,mem_ball,dist_zero_right]; exact hx
    obtain ⟨y,hy,ey⟩ := m
    have h := interior_mono (show capBody ⊆ closedBall (0:E) 1 from inter_subset_left) hy
    rw [interior_closedBall _ one_ne_zero,mem_ball,dist_zero_right] at h
    exact ⟨e,body,by rw [← ey,e.symm_apply_apply]; exact h⟩
  · let R := (Submodule.span ℝ {e 0 - x.val}).orthogonal.reflection
    let g := e.trans R.toHomeomorph
    have atZero : g 0 = x.val := Submodule.reflection_sub (rim.trans hx.symm)
    refine ⟨g,?_,by rw [← atZero,g.symm_apply_apply,norm_zero]; exact zero_lt_one⟩
    change (R ∘ e) '' capBody = _
    rw [image_comp,body]
    ext z
    obtain ⟨y,rfl⟩ := R.surjective z
    rw [R.injective.mem_set_image,mem_closedBall,mem_closedBall,
      dist_zero_right,dist_zero_right,R.norm_map]

theorem p218_l11 : LocalManifoldWithBoundary 2 (Solid 3) := by
  intro x
  obtain ⟨g,hg,hx⟩ := place x
  let U := {p : Solid 3 | ‖g.symm p.val‖ < 1}
  have op : IsOpen U := isOpen_lt (g.symm.continuous.comp continuous_subtype_val).norm
    continuous_const
  have mem (p : Solid 3) : g.symm p.val ∈ capBody := by
    rw [← g.injective.mem_set_image, g.apply_symm_apply,hg]
    exact p.property
  have sub (p : half 2 1) : p.val ∈ capBody :=
    ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact p.property.1.le),p.property.2⟩
  have out (p : half 2 1) : g p.val ∈ closedBall (0:E) 1 := by
    rw [← hg]
    exact mem_image_of_mem _ (sub p)
  refine .inr ⟨1,one_pos,U,op,hx,⟨?_⟩⟩
  exact {
    toFun := fun p => ⟨g.symm p.val.val,p.property,(mem p.val).2⟩
    invFun := fun p => ⟨⟨g p.val,out p⟩,show ‖g.symm (g p.val)‖ < 1 by
      rw [g.symm_apply_apply]; exact p.property.1⟩
    left_inv := fun p => Subtype.ext (Subtype.ext (g.apply_symm_apply _))
    right_inv := fun p => Subtype.ext (g.symm_apply_apply _)
    continuous_toFun := (g.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := ((g.continuous.comp continuous_subtype_val).subtype_mk out).subtype_mk _ }
abbrev ClosedThreeBallHasHalfBallCharts := p218_l11

end
end Kinsey.TopologyOfSurfaces.Chapter10
