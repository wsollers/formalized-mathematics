import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set Chapter01 Chapter02
open scoped Topology ContDiff
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {U V S : Set H} {f g : H → ℂ} {p : H}

-- No removability theorem is needed. The pole at parameter zero is
-- outside the closed slice. On its artificial rim its powers decay.
private lemma slice_zero {T : Set ℂ} {F : ℂ → ℂ}
    (sub : T ⊆ ball 0 2) (one : 1 ∈ T) (out : 0 ∉ closure T)
    (d : DiffContOnCl ℂ F T) (z : ∀ t ∈ frontier T, ‖t‖ < 2 → F t = 0) : F 1 = 0 := by
  have c : IsCompact (closure T) :=
    (isCompact_closedBall 0 2).of_isClosed_subset isClosed_closure
      ((closure_mono sub).trans closure_ball_subset_closedBall)
  obtain ⟨C,b⟩ := c.exists_bound_of_continuousOn d.continuousOn
  have nonneg : 0 ≤ C := (norm_nonneg _).trans (b 1 (subset_closure one))
  have bound (m : ℕ) : ‖F 1‖ ≤ C * ((2:ℝ)⁻¹)^m := by
    have nz (t) (h : t ∈ closure T) : t ≠ 0 := fun e => out (e ▸ h)
    have q : DiffContOnCl ℂ (fun t => F t * (t⁻¹)^m) T :=
      ⟨d.differentiableOn.mul ((differentiableOn_id.inv fun t ht => nz t (subset_closure ht)).pow _),
        d.continuousOn.mul ((continuousOn_id.inv₀ nz).pow _)⟩
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset sub) q
      (C := C * ((2:ℝ)⁻¹)^m) (by
        intro t ht
        by_cases h : ‖t‖ < 2
        · rw [z t ht h,zero_mul,norm_zero]; positivity
        rw [norm_mul,norm_pow,norm_inv]
        exact mul_le_mul (b t (frontier_subset_closure ht))
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (le_of_not_gt h)) m)
          (by positivity) nonneg) (subset_closure one)
    simpa using h
  have l : Tendsto (fun m : ℕ => C * ((2:ℝ)⁻¹)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num)).const_mul C
  exact norm_le_zero_iff.mp (ge_of_tendsto' l bound)

lemma boundary_zero_near (o : IsOpen U) (d : DiffContOnCl ℂ f U)
    (ext : p ∈ closure (closure U)ᶜ)
    (zero : ∀ᶠ y in 𝓝 p, y ∈ frontier U → f y = 0) :
    ∀ᶠ y in 𝓝 p, y ∈ U → f y = 0 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp zero
  have rp : 0 < r/6 := by positivity
  obtain ⟨w,hw,wo⟩ := mem_closure_iff.mp ext _ isOpen_ball (mem_ball_self rp)
  filter_upwards [ball_mem_nhds p rp] with y hy yu
  let L (t : ℂ) := w + t • (y-w)
  let T := L ⁻¹' U ∩ ball (0:ℂ) 2
  have a : Differentiable ℂ L := by unfold L; fun_prop
  have m : MapsTo L T U := fun _ ht => ht.1
  have mc := m.closure a.continuous
  have l1 : L 1 = y := by simp [L,add_comm]
  rw [← l1]
  apply slice_zero (F := f ∘ L) (T := T) inter_subset_right
    ⟨by simpa [mem_preimage,l1],by norm_num [mem_ball]⟩
    (fun e => wo (by simpa [L] using mc e))
    ⟨d.differentiableOn.comp a.differentiableOn m,d.continuousOn.comp a.continuous.continuousOn mc⟩
  intro t ht h2
  have b : ‖y-w‖ < r/3 := by
    rw [← dist_eq_norm_sub]; linarith [mem_ball.mp hy,mem_ball.mp hw,dist_triangle y p w,dist_comm p w]
  have near : L t ∈ ball p r := by
    apply lt_of_le_of_lt (dist_triangle _ w _)
    rw [dist_eq_norm_sub (L t),show L t - w = t • (y-w) by simp [L],norm_smul]
    nlinarith [mem_ball.mp hw,norm_nonneg (y-w)]
  apply h near
  rw [frontier,o.interior_eq]
  refine ⟨mc (frontier_subset_closure ht),fun u => ht.2 ?_⟩
  rw [(show IsOpen T from (o.preimage a.continuous).inter isOpen_ball).interior_eq]
  exact ⟨u,by simpa [mem_ball] using h2⟩

lemma exterior_limit {f₀ : H → ℝ} (o : oriented ∞ U p f₀) : p ∈ closure (closure U)ᶜ := by
  obtain ⟨d,n,z,_⟩ := local_data o.1
  by_contra e
  apply n
  apply IsLocalMax.fderiv_eq_zero
  filter_upwards [o.2,isClosed_closure.isOpen_compl.mem_nhds e] with y h hy
  rw [z]
  exact le_of_not_gt fun u => hy (subset_closure (h.2.mpr u))

theorem proposition_3_2_11 (hu : Chapter00.Domain U) (s : SmoothBoundary U)
    (d : DiffContOnCl ℂ f U) (hp : p ∈ frontier U)
    (z : ∀ᶠ y in 𝓝 p, y ∈ frontier U → f y = 0) : EqOn f 0 U := by
  obtain ⟨r,o⟩ := s.2 p hp
  have near := boundary_zero_near hu.1 d (exterior_limit o) z
  obtain ⟨W,hW,w,pw⟩ := _root_.mem_nhds_iff.mp near
  obtain ⟨y,yw,yu⟩ := mem_closure_iff.mp (frontier_subset_closure hp) _ w pw
  refine extend_germ hu d.differentiableOn (differentiableOn_const 0) yu ?_
  filter_upwards [w.mem_nhds yw,hu.1.mem_nhds yu] with x hx ux using hW hx ux
abbrev BoundaryPatchIdentity := @proposition_3_2_11

theorem p116_l19 (hu : Chapter00.Domain U) (s : SmoothBoundary U)
    (d : DiffContOnCl ℂ f U) (c : DiffContOnCl ℂ g U) (hp : p ∈ frontier U)
    (z : ∀ᶠ y in 𝓝 p, y ∈ frontier U → f y = g y) : EqOn f g U := by
  intro x hx
  exact sub_eq_zero.mp (proposition_3_2_11 hu s
    (f := fun y => f y - g y) ⟨d.differentiableOn.sub c.differentiableOn,
      d.continuousOn.sub c.continuousOn⟩ hp
    (z.mono fun _ h m => sub_eq_zero.mpr (h m)) hx)
abbrev BoundaryDataDetermineSolution := @p116_l19

theorem exercise_3_2_4_corrected (s : Hypersurface ∞ S) (hp : p ∈ S)
    (hu : Chapter00.Domain U) (pu : p ∈ U) (d : DifferentiableOn ℂ f U)
    (c : DifferentiableOn ℂ g U) (e : ∀ᶠ y in 𝓝 p, y ∈ S → f y = g y) :
    EqOn f g U := by
  obtain ⟨r,h⟩ := s p hp
  obtain ⟨dr,n,rp,he⟩ := local_data h
  obtain ⟨_,V,hV,o,dv,_⟩ := h
  obtain ⟨R,hR,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hV (hu.1.mem_nhds pu))
  let W := ball p R ∩ {x | r x < 0}
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hx'⟩
    exact inter_mem (isOpen_ball.mem_nhds hx)
      ((dv.continuousOn.continuousAt (o.mem_nhds (b (ball_subset_closedBall hx)).1)).preimage_mem_nhds
        (gt_mem_nhds hx'))
  have cl : closure W ⊆ U := fun _ hx =>
    (b (closure_ball_subset_closedBall (closure_mono (show W ⊆ ball p R from inter_subset_left) hx))).2
  have pos (x) (hx : x ∈ V) (q : 0 < r x) : x ∉ closure W := by
    intro xc
    have t := (dv.continuousOn.continuousAt (o.mem_nhds hx)).preimage_mem_nhds (lt_mem_nhds q)
    obtain ⟨y,hy,hw⟩ := mem_closure_iff_nhds.mp xc _ t
    exact (show r y < 0 from hw.2).not_ge (show 0 < r y from hy).le
  have out : p ∈ closure (closure W)ᶜ := by
    by_contra hc
    apply n
    apply IsLocalMax.fderiv_eq_zero
    filter_upwards [hV,isClosed_closure.isOpen_compl.mem_nhds hc] with y hy t
    rw [rp]
    exact le_of_not_gt fun q => t (subset_closure (pos y hy q))
  have inn : p ∈ closure W := by
    by_contra hc
    apply n
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards [ball_mem_nhds p hR,isClosed_closure.isOpen_compl.mem_nhds hc] with y hy t
    rw [rp]
    exact le_of_not_gt fun q => t (subset_closure ⟨hy,q⟩)
  have near : ∀ᶠ y in 𝓝 p, y ∈ W → f y - g y = 0 := by
    refine boundary_zero_near op ⟨(d.sub c).mono (subset_closure.trans cl),
      (d.continuousOn.sub c.continuousOn).mono cl⟩ out ?_
    filter_upwards [e,he,ball_mem_nhds p hR,hV] with y ey m hy vy t
    refine sub_eq_zero.mpr (ey (m.mpr (le_antisymm ?_ ?_)))
    · exact le_of_not_gt fun q => pos y vy q (frontier_subset_closure t)
    · exact le_of_not_gt fun q => t.2 (op.interior_eq.symm ▸ (show y ∈ W from ⟨hy,q⟩))
  obtain ⟨A,a,oa,pa⟩ := _root_.mem_nhds_iff.mp near
  obtain ⟨y,ya,yw⟩ := mem_closure_iff.mp inn _ oa pa
  refine extend_germ hu d c (cl (subset_closure yw)) ?_
  filter_upwards [oa.mem_nhds ya,op.mem_nhds yw] with x hx wx using sub_eq_zero.mp (a hx wx)
abbrev HypersurfaceGermIdentity := @exercise_3_2_4_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
