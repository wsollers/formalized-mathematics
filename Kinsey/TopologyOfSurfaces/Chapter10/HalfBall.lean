import Kinsey.TopologyOfSurfaces.Chapter10.Rooms
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter02 Chapter04 Set Metric Topology
noncomputable section

private abbrev E (n : ℕ) := Point (n+1)
private def height (n : ℕ) : E n →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
private def capBody (n : ℕ) := closedBall (0 : E n) 1 ∩ {x | 0 ≤ height n x}
private def axis (n : ℕ) (r : ℝ) : E n := EuclideanSpace.single (Fin.last n) r

private lemma axis_height (n : ℕ) (r : ℝ) : height n (axis n r) = r := by
  change (PiLp.single 2 (Fin.last n) r : E n) (Fin.last n) = r
  exact PiLp.single_eq_same _ _ _

private lemma axis_norm (n : ℕ) (r : ℝ) : ‖axis n r‖ = |r| := by
  unfold axis EuclideanSpace.single
  rw [PiLp.norm_single,Real.norm_eq_abs]

private lemma capModel (n : ℕ) : ∃ e : E n ≃ₜ E n, e '' capBody n = closedBall 0 1 ∧
    ‖e 0‖ = 1 := by
  have hc : Convex ℝ (capBody n) := (convex_closedBall _ _).inter
    (convex_halfSpace_ge (height n).toLinearMap.isLinear 0)
  have hk : IsClosed (capBody n) :=
    isClosed_closedBall.inter (isClosed_le continuous_const (height n).continuous)
  have hi : (interior (capBody n)).Nonempty := by
    let U := ball (0:E n) 1 ∩ {x | 0 < height n x}
    have openU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (height n).continuous)
    have sub : U ⊆ capBody n := by
      intro x inside
      have abovePlane : 0 < height n x := inside.2
      exact ⟨ball_subset_closedBall inside.1,abovePlane.le⟩
    refine ⟨axis n (1/2),interior_maximal sub openU ?_⟩
    change axis n (1/2) ∈ ball (0:E n) 1 ∧ 0 < height n (axis n (1/2))
    norm_num [mem_ball,axis_norm,axis_height]
  have face : (0:E n) ∈ frontier (capBody n) := by
    apply (mem_frontier_iff_notMem_interior (show (0:E n) ∈ capBody n by
      simp [capBody,mem_closedBall])).mpr
    intro h
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have m : axis n (-r/2) ∈ ball (0:E n) r := by
      rw [mem_ball,dist_zero_right,axis_norm,abs_lt]
      constructor <;> linarith
    have a : 0 ≤ height n (axis n (-r/2)) := (hs m).2
    rw [axis_height] at a
    linarith
  obtain ⟨e,_,body,rim⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hi (isBounded_closedBall.subset inter_subset_left)
  rw [hk.closure_eq] at body
  refine ⟨e,body,mem_sphere_zero_iff_norm.mp ?_⟩
  rw [← rim]
  exact mem_image_of_mem _ face

private lemma rimChart {n : ℕ} (x : Solid (n+1)) (hx : ‖x.val‖ = 1) :
    BoundaryPoint n x := by
  obtain ⟨e,body,rim⟩ := capModel n
  let R := (Submodule.span ℝ {e 0 - x.val}).orthogonal.reflection
  let g := e.trans R.toHomeomorph
  have atZero : g 0 = x.val := Submodule.reflection_sub (rim.trans hx.symm)
  have hg : g '' capBody n = closedBall 0 1 := by
    change (R ∘ e) '' capBody n = _
    rw [image_comp,body]
    ext z
    obtain ⟨y,rfl⟩ := R.surjective z
    rw [R.injective.mem_set_image,mem_closedBall,mem_closedBall,
      dist_zero_right,dist_zero_right,R.norm_map]
  have center : g.symm x.val = 0 := by rw [← atZero,g.symm_apply_apply]
  let U := {p : Solid (n+1) | ‖g.symm p.val‖ < 1}
  have op : IsOpen U := isOpen_lt (g.symm.continuous.comp continuous_subtype_val).norm
    continuous_const
  have mem (p : Solid (n+1)) : g.symm p.val ∈ capBody n := by
    rw [← g.injective.mem_set_image, g.apply_symm_apply,hg]
    exact p.property
  have sub (p : half n 1) : p.val ∈ capBody n :=
    ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact p.property.1.le),p.property.2⟩
  have out (p : half n 1) : g p.val ∈ closedBall (0:E n) 1 := by
    rw [← hg]
    exact mem_image_of_mem _ (sub p)
  let chart : U ≃ₜ half n 1 := {
    toFun := fun p => ⟨g.symm p.val.val,p.property,(mem p.val).2⟩
    invFun := fun p => ⟨⟨g p.val,out p⟩,show ‖g.symm (g p.val)‖ < 1 by
      rw [g.symm_apply_apply]; exact p.property.1⟩
    left_inv := fun p => Subtype.ext (Subtype.ext (g.apply_symm_apply _))
    right_inv := fun p => Subtype.ext (g.symm_apply_apply _)
    continuous_toFun := (g.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := ((g.continuous.comp continuous_subtype_val).subtype_mk out).subtype_mk _ }
  exact ⟨1,one_pos,U,op,show ‖g.symm x.val‖ < 1 by simp [center],chart,center⟩

private lemma insideChart {n : ℕ} (x : Solid n) (hx : ‖x.val‖ < 1) : RoundAt n x := by
  let U := {p : Solid n | ‖p.val‖ < 1}
  have op : IsOpen U := isOpen_lt continuous_subtype_val.norm continuous_const
  refine ⟨U,op,hx,⟨?_⟩⟩
  exact {
    toFun := fun p => ⟨p.val.val,mem_ball_zero_iff.mpr p.property⟩
    invFun := fun p => ⟨⟨p.val,ball_subset_closedBall p.property⟩,mem_ball_zero_iff.mp p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

lemma chartAlternatives {X : Type} [TopologicalSpace X] {n : ℕ}
    (charts : ∀ x : X, RoundAt (n+1) x ∨ BoundaryPoint n x) :
    LocalManifoldWithBoundary n X := by
  intro x
  rcases charts x with h | ⟨r,hr,U,op,hx,e,_⟩
  · exact .inl h
  exact .inr ⟨r,hr,U,op,hx,⟨e⟩⟩

lemma solidCharts (n : ℕ) : LocalManifoldWithBoundary n (Solid (n+1)) := by
  apply chartAlternatives
  intro x
  exact (bound x).lt_or_eq.imp (insideChart x) (rimChart x)

theorem p218_l11 : LocalManifoldWithBoundary 2 (Solid 3) := solidCharts 2
abbrev ClosedThreeBallHasHalfBallCharts := p218_l11

-- In a putative full chart move the interior of its unit ball slightly
-- towards a point above the flat face. The rim stays fixed, so radial
-- projection in chart coordinates would give a forbidden retraction.
private lemma flatFace {n : ℕ} {r : ℝ} (hr : 0 < r) (p : half n r) (hp : p.val = 0) :
    ¬ RoundAt (n+1) p := by
  intro round
  obtain ⟨U,hU,hu,⟨e⟩⟩ := (p071_l04 p).mp round
  let c := e ⟨p,hu⟩
  let j (x : Solid (n+1)) := (e.symm (c+x.val)).val
  have hj : Continuous j := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_const.add continuous_subtype_val))
  let a := axis n (r/2)
  have ha : a ∈ ball (0 : E n) r := by
    unfold a
    rw [mem_ball_zero_iff,axis_norm,abs_of_pos (by positivity)]
    linarith
  let w (t : I) (x : Solid (n+1)) := t.val * (1 - ‖x.val‖)
  have weights (t x) : 0 ≤ w t x ∧ w t x ≤ 1 := by
    exact ⟨mul_nonneg t.property.1 (sub_nonneg.mpr (bound x)),
      (mul_le_of_le_one_right t.property.1 (sub_le_self _ (norm_nonneg _))).trans t.property.2⟩
  let move (t : I) (x : Solid (n+1)) := (1 - w t x) • (j x).val + w t x • a
  have above (t x) : w t x * (r/2) ≤ height n (move t x) := by
    have h : 0 ≤ height n (j x).val := (j x).property.2
    simp only [move,map_add,map_smul,smul_eq_mul,a,axis_height]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (weights t x).2) h)
  have inside (t x) : move t x ∈ half n r := by
    refine ⟨mem_ball_zero_iff.mp ?_,(mul_nonneg (weights t x).1 (by positivity)).trans (above t x)⟩
    exact convex_ball (0 : E n) r (mem_ball_zero_iff.mpr (j x).property.1) ha
      (sub_nonneg.mpr (weights t x).2) (weights t x).1 (sub_add_cancel _ _)
  let H (z : I × Solid (n+1)) : half n r := ⟨move z.1 z.2,inside _ _⟩
  have hc : Continuous H := by
    have cj : Continuous (fun z : I × Solid (n+1) => (j z.2).val) :=
      continuous_subtype_val.comp (hj.comp continuous_snd)
    have cw : Continuous (fun z : I × Solid (n+1) => w z.1 z.2) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd).norm)
    exact (((continuous_const.sub cw).smul cj).add (cw.smul continuous_const)).subtype_mk _
  have fixed (t x) (h : w t x = 0) : H (t,x) = j x := by
    apply Subtype.ext
    change move t x = _
    simp [move,h]
  letI : CompactSpace (Solid (n+1)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨V,W,hV,_,hv,hw,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:I))) (isCompact_univ (X := Solid (n+1))) (hU.preimage hc)
    (by
      rintro ⟨t,x⟩ ⟨ht,_⟩
      change t = 0 at ht
      change H (t,x) ∈ U
      rw [ht,fixed 0 x (by simp [w])]
      exact (e.symm (c+x.val)).property)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV 0 (hv (mem_singleton _))
  let t : I := ⟨min (δ/2) 1,le_min (by positivity) zero_le_one,min_le_right _ _⟩
  have ht : 0 < t.val := lt_min (by positivity) one_pos
  have htV : t ∈ V := by
    apply hball
    rw [mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |t.val - 0| < δ
    rw [sub_zero,abs_of_pos ht]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let k (x : Solid (n+1)) : U := ⟨H (t,x),sub (show (t,x) ∈ V ×ˢ W from ⟨htV,hw trivial⟩)⟩
  have ck : Continuous k := (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let d (x : Solid (n+1)) := e (k x) - c
  have cd : Continuous d := (e.continuous.comp ck).sub continuous_const
  have rim (z : Skin (n+1)) : d (includeSkin z) = z.val := by
    have hwz : w t (includeSkin z) = 0 := by simp [w,includeSkin,unit]
    have hk : k (includeSkin z) = e.symm (c+z.val) := Subtype.ext (fixed t _ hwz)
    unfold d
    rw [hk,e.apply_symm_apply,add_sub_cancel_left]
  have nz (x : Solid (n+1)) : d x ≠ 0 := by
    intro hz
    rcases (bound x).lt_or_eq with h|h
    · have eq : k x = ⟨p,hu⟩ := e.injective (sub_eq_zero.mp hz)
      have hit : move t x = 0 := (congrArg (fun y : U => y.val.val) eq).trans hp
      have positive : 0 < w t x * (r/2) :=
        mul_pos (mul_pos ht (sub_pos.mpr h)) (by positivity)
      have bad := positive.trans_le (above t x)
      rw [hit,map_zero] at bad
      exact lt_irrefl _ bad
    have hx : d x = x.val := rim ⟨x.val,mem_sphere_zero_iff_norm.mpr h⟩
    exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero) (hx.symm.trans hz)
  apply theorem_10_1 n
  refine ⟨fun x => ⟨‖d x‖⁻¹ • d x,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (nz x))⟩,
    ((cd.norm.inv₀ fun x => norm_ne_zero_iff.mpr (nz x)).smul cd).subtype_mk _,fun z => ?_⟩
  apply Subtype.ext
  change ‖d (includeSkin z)‖⁻¹ • d (includeSkin z) = z.val
  rw [rim,unit,inv_one,one_smul]

lemma round_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) (x : X) (n : ℕ) :
    RoundAt n (f x) ↔ RoundAt n x := by
  obtain ⟨g,hg,rfl⟩ := hf x
  exact ⟨Chapter07.transportChart g hg,fun h =>
    Chapter07.transportChart g.symm (g.map_source hg) (by rw [g.left_inv hg]; exact h)⟩

lemma boundary_not_round {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (h : BoundaryPoint n x) : ¬ RoundAt (n+1) x := by
  obtain ⟨r,hr,U,hU,hx,e,center⟩ := h
  let f := (Subtype.val : U → X) ∘ e.symm
  have hf : IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  let z := e ⟨x,hx⟩
  have hz : f z = x := by simp [f,z]
  intro round
  exact flatFace hr z center ((round_image hf.isLocalHomeomorph z _).mp (by rw [hz]; exact round))

theorem p140_l02_manifold (n : ℕ) :
    LocalManifoldWithBoundary n (Solid (n+1)) ∧
    ∀ x : Solid (n+1), BoundaryPoint n x ↔ x.val ∈ sphere (0 : Point (n+1)) 1 := by
  refine ⟨solidCharts n,fun x => ?_⟩
  rw [mem_sphere_zero_iff_norm]
  exact ⟨fun h => (bound x).eq_or_lt.resolve_right
    (fun lt => boundary_not_round h (insideChart x lt)),rimChart x⟩
abbrev IntrinsicBoundaryOfClosedBall := p140_l02_manifold

end
end Kinsey.TopologyOfSurfaces.Chapter10
