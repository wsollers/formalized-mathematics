import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Extensions

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Set Filter Metric Chapter01 Chapter02
open scoped Topology ContDiff

variable {n : ℕ} {M K : Set (Space n)} {p v : Space n} {r : Space n → ℝ}

-- The real quadratic part on the chosen line need not be positive.
-- Cancel its two harmonic coefficients with a quadratic normal displacement.
private lemma correction (h : DefiningFunction ∞ M p r)
    (l : 0 < (ComplexHessian r p v v).re) :
    ∃ u : Space n, ∀ w ∈ sphere (0:ℂ) 1,
      0 < Hessian r p (w • v) (w • v) + fderiv ℝ r p ((2:ℝ) • (w^2 • u)) := by
  let D := fderiv ℝ r p
  let H := Hessian r p
  have nz : D.toLinearMap ≠ 0 := fun e => (local_data h).2.1
    (ContinuousLinearMap.ext fun y => DFunLike.congr_fun e y)
  obtain ⟨x,hx⟩ := LinearMap.surjective nz 1
  change D x = 1 at hx
  let b := D (I • x)
  let a := (1+b^2)⁻¹ • (x + b • I • x)
  have da : D a = 1 := by
    simp only [a,map_smul,map_add,hx,smul_eq_mul]
    change (1+b^2)⁻¹ * (1 + b*b) = 1
    rw [← sq,inv_mul_cancel₀ (by positivity)]
  have ia : D (I • a) = 0 := by
    unfold a
    rw [smul_comm I (1+b^2)⁻¹,smul_add,smul_comm I b,J_sq]
    simp [hx,b]
  let c := (H (I • v) (I • v) - H v v)/4
  let d := H v (I • v)/2
  let u := c • a + d • I • a
  have du : D u = c := by simp [u,da,ia]
  have iu : D (I • u) = -d := by
    unfold u; rw [smul_add,smul_comm I c,smul_comm I d,J_sq]; simp [ia,da]
  have eq (w : ℂ) (y : Space n) : w • y = w.re • y + w.im • I • y := by
    conv_lhs => rw [← re_add_im w,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  have sym : H (I • v) v = H v (I • v) :=
    (local_data h).1.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) _ _
  refine ⟨u,fun w hw => ?_⟩
  have one : w.re*w.re + w.im*w.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,show ‖w‖ = 1 by simpa [mem_sphere] using hw,one_pow]
  have pos : 0 < (H v v + H (I • v) (I • v))/4 := by
    simpa only [ComplexHessian,p068_l03] using l
  change 0 < H (w • v) (w • v) + D ((2:ℝ) • (w^2 • u))
  rw [eq w v,eq (w^2) u]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,du,iu,sym,sq,mul_re,mul_im,c,d]
  apply lt_of_lt_of_eq (mul_pos (show (0:ℝ) < 2 by norm_num) pos)
  linear_combination -(H v v + H (I • v) (I • v))/2 * one

set_option maxHeartbeats 800000 in
theorem p126_l38 (h : DefiningFunction ∞ M p r) (t : v ∈ ComplexTangent r p)
    (l : 0 < (ComplexHessian r p v v).re) :
    ∃ L : ℂ → Space n, Differentiable ℂ L ∧ L 0 = p ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), 0 < r (L z) := by
  obtain ⟨u,hu⟩ := correction h l
  obtain ⟨c,_,rp,_⟩ := local_data h
  obtain ⟨_,V,hV,o,reg,_⟩ := h
  let L (z : ℂ) := p + z • v + z^2 • u
  let P (q : ℝ × ℂ) := p + q.1 • (q.2 • v) + q.1^2 • (q.2^2 • u)
  let A (q : ℝ × ℂ) := q.2 • v + (2*q.1) • (q.2^2 • u)
  let B (q : ℝ × ℂ) := (2:ℝ) • (q.2^2 • u)
  let Q (q : ℝ × ℂ) :=
    Hessian r (P q) (A q) (A q) + fderiv ℝ r (P q) (B q)
  have cp : Continuous P := by unfold P; fun_prop
  have ca : Continuous A := by unfold A; fun_prop
  have cb : Continuous B := by unfold B; fun_prop
  have d : ContDiffAt ℝ 1 (fderiv ℝ r) p := c.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ w ∈ sphere (0:ℂ) 1, P (s,w) ∈ V ∧ 0 < Q (s,w) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    have e : P (0,w) = p := by simp [P]
    have dc : ContDiffAt ℝ 1 (fderiv ℝ r) (P (0,w)) := by rwa [e]
    have cq : ContinuousAt Q (0,w) :=
      ((((dc.continuousAt_fderiv one_ne_zero).comp cp.continuousAt).clm_apply ca.continuousAt).clm_apply
        ca.continuousAt).add ((dc.continuousAt.comp cp.continuousAt).clm_apply cb.continuousAt)
    exact Eventually.and (cp.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (P (0,w)) by rwa [e]) :
      ∀ᶠ q in 𝓝 ((0:ℝ),w), P q ∈ V)
      (cq.eventually (lt_mem_nhds (show 0 < Q (0,w) by simpa [Q,e,A,B] using hu w hw)))
  obtain ⟨δ,hδ,m⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨L,by unfold L; fun_prop,by simp [L],?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) hδ)).filter_mono nhdsWithin_le_nhds] with z nz hz
  have pos := norm_pos_iff.mpr (show z ≠ 0 from nz)
  let w := ‖z‖⁻¹ • z
  have hw : w ∈ sphere (0:ℂ) 1 := by simp [w,mem_sphere,norm_smul,abs_of_pos pos,pos.ne']
  let f (s : ℝ) := r (P (s,w))
  let g (s : ℝ) := fderiv ℝ r (P (s,w)) (A (s,w))
  let T := Icc (0:ℝ) ‖z‖
  have near (s) (hs : s ∈ T) : P (s,w) ∈ V ∧ 0 < Q (s,w) :=
    m (show s ∈ ball 0 δ by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact hs.2.trans_lt (by simpa [mem_ball] using hz)) w hw
  have dp (s : ℝ) : HasDerivAt (fun a => P (a,w)) (A (s,w)) s := by
    simpa [P,A,Pi.pow_def] using! (((hasDerivAt_id' s).smul_const (w • v)).const_add p).add
      (((hasDerivAt_id' s).pow 2).smul_const (w^2 • u))
  have df (s) (hs : s ∈ T) : HasDerivAt f (g s) s :=
    ((reg.contDiffAt (o.mem_nhds (near s hs).1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s (dp s)
  have dg (s) (hs : s ∈ T) : HasDerivAt g (Q (s,w)) s := by
    have dc : ContDiffAt ℝ 1 (fderiv ℝ r) (P (s,w)) :=
      (reg.contDiffAt (o.mem_nhds (near s hs).1)).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have da : HasDerivAt (fun a => A (a,w)) (B (s,w)) s := by
      simpa [A,B] using (((hasDerivAt_id' s).const_mul 2).smul_const (w^2 • u)).const_add (w • v)
    simpa [g,Q,Hessian,p058_l58,Function.comp_def,add_comm] using
      ((dc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (dp s)).clm_apply da
  have grow : StrictMonoOn g T := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => (dg s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(dg s (interior_subset hs)).deriv]; exact (near s (interior_subset hs)).2
  have g0 : g 0 = 0 := by
    have e : w • v = w.re • v + w.im • I • v := by
      conv_lhs => rw [← re_add_im w,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
    simp [g,P,A,e,show fderiv ℝ r p v = 0 from t.1,show fderiv ℝ r p (I • v) = 0 from t.2]
  have incr : StrictMonoOn f T := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(df s (interior_subset hs)).deriv,← g0]
    exact grow (left_mem_Icc.mpr pos.le) (interior_subset hs)
      (show s ∈ Ioo 0 ‖z‖ by simpa [T] using hs).1
  have endp : P (‖z‖,w) = L z := by
    have eq : (‖z‖:ℂ)*w = z := by rw [← smul_eq_mul,Complex.coe_smul]; exact smul_inv_smul₀ pos.ne' _
    unfold P L
    simp only [← Complex.coe_smul,ofReal_pow,smul_smul,← mul_pow,eq]
  simpa [f,endp,show P (0,w) = p by simp [P],rp] using
    incr (left_mem_Icc.mpr pos.le) (right_mem_Icc.mpr pos.le) pos
abbrev PositiveLeviContactDisc := @p126_l38

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
