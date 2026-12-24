import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Cayley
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

section NormalSlices

-- An affine slice has constant differential. Its real Hessian is
-- obtained by feeding that same differential into both arguments.
private lemma affineSliceJet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y → ℝ} (L : ℂ →L[ℝ] Y) (y : Y) (z : ℂ)
    (sm : ContDiffAt ℝ 2 g (y + L z)) :
    let s := fun t => g (y + L t)
    fderiv ℝ s z = (fderiv ℝ g (y + L z)).comp L ∧
      ∀ v, Hessian s z v v = Hessian g (y + L z) (L v) (L v) := by
  intro s
  let A (t) := y + L t
  have da (t) : HasFDerivAt A L t := L.hasFDerivAt.const_add y
  have first : fderiv ℝ s =ᶠ[𝓝 z] fun t => (fderiv ℝ g (A t)).comp L := by
    filter_upwards [(da z).continuousAt.eventually (sm.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp t (da t)).fderiv
  have regular : ContDiffAt ℝ 1 (fderiv ℝ g) (A z) := sm.fderiv_right (by norm_num)
  have along := regular.differentiableAt_one.hasFDerivAt.comp z (da z)
  refine ⟨first.self_of_nhds,fun v => ?_⟩
  unfold Hessian p058_l58
  erw [first.fderiv_eq,(along.clm_comp (hasFDerivAt_const L z)).fderiv]
  simp [A]

-- Choose a positive coordinate for z₁, retaining the indexing of
-- Lemma 2.3.9. Translation along this axis leaves the height fixed.
def lewyAxis (i : Fin n) : ℂ →L[ℝ] Space n × ℝ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1 : Space n) |>.restrictScalars ℝ).prod 0

def lewyGraph (signs : Fin n → ℝ) (R : Space n × ℝ → ℝ) (y : Space n × ℝ) :=
  signedSquares signs y.1 + R y

def lewySlice (signs : Fin n → ℝ) (R : Space n × ℝ → ℝ) (i : Fin n)
    (x : Space n × ℂ) (t : ℂ) :=
  lewyGraph signs R ((x.1,x.2.re) + lewyAxis i t) - x.2.im

private lemma axisSquares {signs : Fin n → ℝ} {i : Fin n} (positive : 0 < signs i) (t : ℂ) :
    signedSquares signs (lewyAxis i t).1 = ‖t‖^2 := by
  have entry (j : Fin n) : (lewyAxis i t).1 j = if j = i then t else 0 := by
    change (t • (Pi.single i 1 : Space n)) j = _
    by_cases h : j = i <;> simp [h]
  rw [signedSquares,Finset.sum_filter,Finset.sum_filter]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
  · simp [entry,positive,positive.not_gt]
  all_goals simp_all

private lemma graphJets (signs : Fin n → ℝ) {R : Space n × ℝ → ℝ} (third : p060_l26 3 R 0)
    {i : Fin n} (positive : 0 < signs i) :
    let g := lewyGraph signs R
    ContDiffAt ℝ 2 g 0 ∧ g 0 = 0 ∧ (∀ v, fderiv ℝ g 0 (lewyAxis i v) = 0) ∧
      ∀ v, Hessian g 0 (lewyAxis i v) (lewyAxis i v) = 2 * ‖v‖^2 := by
  intro g
  let L := lewyAxis i
  let S (x : Space n × ℝ) := signedSquares signs x.1
  have ds : ContDiff ℝ 2 S := by
    unfold S signedSquares
    apply ContDiff.sub
    all_goals
      apply ContDiff.sum
      intro j _
      exact (contDiff_norm_sq ℝ).comp (by fun_prop)
  have smooth : ContDiffAt ℝ 2 R 0 := third.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have value : R 0 = 0 := by
    simpa [iteratedFDeriv_zero_apply] using
      congrArg (fun L => L (0 : Fin 0 → Space n × ℝ)) (third.2 0 (by decide))
  have linear : fderiv ℝ R 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [iteratedFDeriv_one_apply] using
      congrArg (fun L => L ![x]) (third.2 1 (by decide))
  have quadratic : fderiv ℝ (fderiv ℝ R) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    simpa [iteratedFDeriv_two_apply] using
      congrArg (fun L => L ![x,y]) (third.2 2 (by decide))
  have first : fderiv ℝ g =ᶠ[𝓝 0] fun x => fderiv ℝ S x + fderiv ℝ R x := by
    filter_upwards [smooth.eventually (by simp)] with x hx
    exact ((ds.differentiable (by simp) x).hasFDerivAt.add
      (hx.differentiableAt (by simp)).hasFDerivAt).fderiv
  have second : Hessian g 0 = Hessian S 0 := by
    have a : ContDiffAt ℝ 1 (fderiv ℝ S) 0 := ds.contDiffAt.fderiv_right (by norm_num)
    have b : ContDiffAt ℝ 1 (fderiv ℝ R) 0 := smooth.fderiv_right (by norm_num)
    unfold Hessian p058_l58
    erw [first.fderiv_eq,(a.differentiableAt_one.hasFDerivAt.add
      b.differentiableAt_one.hasFDerivAt).fderiv,quadratic,add_zero]
  have jet := affineSliceJet L 0 0 (g := S) ds.contDiffAt
  have restriction : (fun t => S (0 + L t)) = fun t => radial t + 1 := by
    funext t
    simp only [zero_add,S,L,axisSquares positive,radial,sub_add_cancel]
  dsimp only at jet
  rw [restriction,map_zero,add_zero] at jet
  have slope : fderiv ℝ (fun t : ℂ => radial t + 1) = fderiv ℝ radial := by
    funext t; rw [fderiv_add_const]
  refine ⟨ds.contDiffAt.add smooth,by simp [g,lewyGraph,signedSquares,value],?_,?_⟩
  · intro v
    simp only [first.self_of_nhds,linear,add_zero]
    have h := congrArg (fun a : ℂ →L[ℝ] ℝ => a v) jet.1
    rw [slope,radial_deriv] at h
    simpa [L] using h.symm
  · intro v
    rw [second,← jet.2 v]
    unfold Hessian p058_l58
    rw [slope]
    exact (radial_hess 0 v v).trans (by rw [real_inner_self_eq_norm_sq])

-- Test the Hessian along the segment between any two points of a
-- slice. A positive second derivative gives strict convexity, and a
-- vanishing initial slope gives a strict minimum at the initial point.
private lemma strictSliceFromCurvature {D : Set ℂ} {f : ℂ → ℝ}
    (cv : Convex ℝ D) (reg : ∀ z ∈ D, ContDiffAt ℝ 2 f z)
    (pos : ∀ z ∈ D, ∀ v : ℂ, v ≠ 0 → 0 < Hessian f z v v) :
    StrictConvexOn ℝ D f ∧ (0 ∈ D → fderiv ℝ f 0 = 0 → ∀ z ∈ D, z ≠ 0 → f 0 < f z) := by
  let T := Icc (0 : ℝ) 1
  have test (x) (hx : x ∈ D) (y) (hy : y ∈ D) (diff : x ≠ y) :
      let path (t : ℝ) := x + t • (y - x)
      StrictConvexOn ℝ T (f ∘ path) ∧ (fderiv ℝ f x = 0 → f x < f y) := by
    intro path
    let v := y - x
    let slope (t) := fderiv ℝ f (path t) v
    have vel (t) : HasDerivAt path v t := by
      simpa [path,v] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    have inside (t) (ht : t ∈ T) : path t ∈ D := by
      have eq : path t = AffineMap.lineMap x y t := by
        rw [AffineMap.lineMap_apply_module']; exact add_comm _ _
      rw [eq]
      exact cv.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
    have first (t) (ht : t ∈ T) : HasDerivAt (f ∘ path) (slope t) t :=
      ((reg _ (inside t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (vel t)
    have second (t) (ht : t ∈ T) : HasDerivAt slope (Hessian f (path t) v v) t := by
      have d : ContDiffAt ℝ 1 (fderiv ℝ f) (path t) :=
        (reg _ (inside t ht)).fderiv_right (by norm_num)
      have along := d.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (vel t)
      simpa [slope,Function.comp_def,Hessian,p058_l58] using along.clm_apply (hasDerivAt_const t v)
    have increasing : StrictMonoOn slope T := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (second t ht).continuousAt.continuousWithinAt)
      intro t ht
      rw [(second t (interior_subset ht)).deriv]
      exact pos _ (inside _ (interior_subset ht)) v (sub_ne_zero.mpr diff.symm)
    have cont : ContinuousOn (f ∘ path) T := fun t ht => (first t ht).continuousAt.continuousWithinAt
    constructor
    · apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) cont
      intro a ha b hb lt
      rw [(first a (interior_subset ha)).deriv,(first b (interior_subset hb)).deriv]
      exact increasing (interior_subset ha) (interior_subset hb) lt
    · intro zero
      have initial : slope 0 = 0 := by simp [slope,path,zero]
      have grow : StrictMonoOn (f ∘ path) T := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont
        intro t ht
        rw [(first t (interior_subset ht)).deriv,← initial]
        exact increasing (left_mem_Icc.mpr zero_le_one) (interior_subset ht)
          (show t ∈ Ioo (0 : ℝ) 1 by simpa [T] using ht).1
      simpa [path,add_comm] using grow (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) zero_lt_one
  refine ⟨⟨cv,?_⟩,fun center zero z hz ne => (test _ center z hz ne.symm).2 zero⟩
  intro x hx y hy ne a b ha hb total
  have step := (test x hx y hy ne).1.2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb total
  have eq : x + b • (y-x) = a • x + b • y := by
    rw [show a = 1-b by linarith]; module
  simpa only [Function.comp_apply,smul_eq_mul,mul_one,mul_zero,zero_add,zero_smul,
    one_smul,add_zero,eq,show x + (y-x) = y by abel] using step

-- Continuity on the compact unit circle gives a common radius for
-- positive Hessians, including all nearby choices of the other coordinates.
private lemma lewyControl (signs : Fin n → ℝ) {R : Space n × ℝ → ℝ}
    (third : p060_l26 3 R 0) {i : Fin n} (positive : 0 < signs i) :
    let φ := lewySlice signs R i
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ ball (0 : Space n × ℂ) δ, StrictConvexOn ℝ (closedBall 0 δ) (φ x) ∧
        ∀ z ∈ closedBall (0 : ℂ) δ, ContDiffAt ℝ 2 (φ x) z ∧
          ∀ v ≠ 0, 0 < Hessian (φ x) z v v) ∧
      φ 0 0 = 0 ∧ (∀ z ∈ closedBall (0 : ℂ) δ, z ≠ 0 → 0 < φ 0 z) ∧
      ∀ z ∈ sphere (0 : ℂ) δ, 0 < φ 0 z := by
  intro φ
  let g := lewyGraph signs R
  let L := lewyAxis i
  obtain ⟨sm,value,flat,hess⟩ := graphJets signs third positive
  have grad : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := sm.fderiv_right (by norm_num)
  have uniform : ∀ᶠ y in 𝓝 (0 : Space n × ℝ), ∀ v ∈ sphere (0 : ℂ) 1,
      0 < Hessian g y (L v) (L v) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have slope := L.continuous.continuousAt.comp (continuousAt_snd (p := ((0 : Space n × ℝ),v)))
    have c : ContinuousAt (fun w : (Space n × ℝ) × ℂ =>
        Hessian g w.1 (L w.2) (L w.2)) (0,v) :=
      (((grad.continuousAt_fderiv (by simp)).comp (f := Prod.fst)
        (x := ((0 : Space n × ℝ),v)) continuousAt_fst).clm_apply slope).clm_apply slope
    have norm : ‖v‖ = 1 := by simpa [mem_sphere] using hv
    exact c.eventually (lt_mem_nhds (show 0 < Hessian g 0 (L v) (L v) by
      rw [hess,norm]; norm_num))
  let point (w : (Space n × ℂ) × ℂ) := (w.1.1,w.1.2.re) + L w.2
  have cont : Continuous point := by unfold point; fun_prop
  have origin : point 0 = 0 := by simp [point]
  have near : ∀ᶠ w in 𝓝 (0 : (Space n × ℂ) × ℂ),
      ContDiffAt ℝ 2 g (point w) ∧ ∀ v ∈ sphere (0 : ℂ) 1,
        0 < Hessian g (point w) (L v) (L v) := by
    have tend : Tendsto point (𝓝 0) (𝓝 0) := by
      simpa only [origin] using cont.continuousAt (x := 0) |>.tendsto
    exact tend.eventually ((sm.eventually (by simp)).and uniform)
  obtain ⟨δ,pos,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  have valid (x : Space n × ℂ) (hx : x ∈ ball 0 δ) (z : ℂ) (hz : z ∈ closedBall 0 δ) :
      ContDiffAt ℝ 2 (φ x) z ∧ ∀ v ≠ 0, 0 < Hessian (φ x) z v v := by
    have pair : (x,z) ∈ closedBall (0 : (Space n × ℂ) × ℂ) δ := by
      rw [mem_closedBall,Prod.dist_eq]
      exact max_le (mem_ball.mp hx).le (mem_closedBall.mp hz)
    obtain ⟨reg,good⟩ := fit pair
    let base := (x.1,x.2.re)
    let s (t) := g (base + L t)
    have regular : ContDiffAt ℝ 2 g ((fun t => base + L t) z) := reg
    have ds : ContDiffAt ℝ 2 s z := ContDiffAt.comp (g := g)
      (f := fun t => base + L t) z regular (by fun_prop)
    refine ⟨ds.sub contDiffAt_const,?_⟩
    have shift : fderiv ℝ (φ x) = fderiv ℝ s := by
      funext t
      change fderiv ℝ (fun u => s u - x.2.im) t = _
      rw [fderiv_sub_const]
    intro v ne
    have eq : Hessian (φ x) z v v = Hessian g (point (x,z)) (L v) (L v) := by
      unfold Hessian p058_l58
      rw [shift]
      exact (affineSliceJet L base z (g := g) reg).2 v
    rw [eq]
    have hn := norm_pos_iff.mpr ne
    have unit : ‖v‖⁻¹ • v ∈ sphere (0 : ℂ) 1 := by simp [hn.ne']
    have h := good _ unit
    simp only [map_smul,smul_apply,smul_eq_mul] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)
  have strict (x : Space n × ℂ) (hx : x ∈ ball 0 δ) :=
    strictSliceFromCurvature (f := φ x) (convex_closedBall 0 δ)
      (fun z hz => (valid x hx z hz).1) (fun z hz => (valid x hx z hz).2)
  have center : φ 0 0 = 0 := by simpa [φ,lewySlice,show ((0 : Space n),(0 : ℝ)) = 0 from rfl] using value
  have slope : fderiv ℝ (φ 0) 0 = 0 := by
    have slope := (affineSliceJet L 0 0 (g := g) (by simpa using sm)).1
    simp only [map_zero,add_zero] at slope
    have eq : φ 0 = fun t => g (0 + L t) := by
      funext t; simp [φ,g,L,lewySlice,show ((0 : Space n),(0 : ℝ)) = 0 from rfl]
    rw [eq,slope]
    apply ContinuousLinearMap.ext
    exact flat
  have minimum (z : ℂ) (hz : z ∈ closedBall 0 δ) (ne : z ≠ 0) : 0 < φ 0 z := by
    rw [← center]
    exact (strict 0 (mem_ball_self pos)).2 (mem_closedBall_self pos.le) slope z hz ne
  refine ⟨δ,pos,fun x hx => ⟨(strict x hx).1,valid x hx⟩,center,minimum,?_⟩
  intro z hz
  exact minimum z (sphere_subset_closedBall hz) (by intro h; exact pos.ne (by simpa [h] using hz))

-- The given equation may define the hypersurface only locally.
-- Near its regular level it nevertheless orients its own negative side.
private lemma negativeSide {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : Set X} {p : X} {r : X → ℝ} (reg : p054_l20 ∞ S p r) :
    oriented ∞ {y | r y < 0} p r := by
  let U := {y | r y < 0}
  obtain ⟨onM,V,near,op,smooth,level⟩ := reg
  have cl (x) (hx : x ∈ V) : x ∈ closure U ↔ r x ≤ 0 := by
    constructor
    · intro hit
      by_contra! pos
      have cont := smooth.continuousOn.continuousAt (op.mem_nhds hx)
      obtain ⟨z,hz,neg⟩ := (mem_closure_iff_frequently.mp hit |>.and_eventually
        (cont.eventually (lt_mem_nhds pos))).exists
      exact (show r z < 0 from hz).not_ge (le_of_lt neg)
    intro nonpos
    rcases nonpos.eq_or_lt with zero|neg
    · have localReg : p054_l20 ∞ S x r :=
        ⟨(level x hx).2.mpr zero,V,op.mem_nhds hx,op,smooth,level⟩
      obtain ⟨v,hv⟩ := (p054_l42 localReg).1
      have tend : Tendsto (fun t : ℝ => x + t • (-v)) (𝓝[>] 0) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x+t • (-v)) by fun_prop).continuousWithinAt
          (x := 0) (s := Ioi 0) |>.tendsto
      exact mem_closure_of_tendsto tend (hv.mono fun _ h => h.1)
    exact subset_closure neg
  have edge (x) (hx : x ∈ V) : x ∈ frontier U ↔ r x = 0 := by
    have inside : x ∈ interior U ↔ r x < 0 :=
      ⟨fun h => (show x ∈ U from interior_subset h),fun h => mem_interior_iff_mem_nhds.mpr
        ((smooth.continuousOn.continuousAt (op.mem_nhds hx)).eventually (gt_mem_nhds h))⟩
    rw [frontier,Set.mem_sdiff,cl x hx,inside]
    exact ⟨fun h => le_antisymm h.1 (not_lt.mp h.2),fun h => ⟨h.le,h.ge.not_gt⟩⟩
  have pV := mem_of_mem_nhds near
  refine ⟨⟨(edge p pV).mpr ((level p pV).2.mp onM),V,near,op,smooth,
    fun x hx => ⟨(level x hx).1,edge x hx⟩⟩,?_⟩
  filter_upwards [near] with x hx
  exact ⟨Iff.rfl,(not_congr (cl x hx)).trans not_le⟩

-- Page 126. Retain a positive eigenvalue index i for the distinguished
-- first coordinate, so a final permutation of the coordinates is unnecessary.
theorem p126_l26 {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] {M : Set X} {p : X} {r : X → ℝ}
    (dim : Module.finrank ℂ X = n + 1) (reg : p054_l20 ∞ M p r)
    (pos : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) :
    ∃ (P : Space n × ℂ → X) (G : X → Space n × ℂ) (signs : Fin n → ℝ)
      (i : Fin n) (R : Space n × ℝ → ℝ),
      Differentiable ℂ P ∧ P 0 = p ∧ G p = 0 ∧ (∀ᶠ x in 𝓝 0, G (P x) = x) ∧
      (∀ᶠ y in 𝓝 p, P (G y) = y ∧ DifferentiableAt ℂ G y) ∧
      0 < signs i ∧ p060_l26 3 R 0 ∧
      (∀ᶠ x in 𝓝 0, (P x ∈ M ↔ x.2.im = lewyGraph signs R (x.1,x.2.re)) ∧
        (r (P x) < 0 ↔ lewyGraph signs R (x.1,x.2.re) < x.2.im)) ∧
      let φ := lewySlice signs R i
      ∃ δ : ℝ, 0 < δ ∧
        (∀ x ∈ ball (0 : Space n × ℂ) δ, StrictConvexOn ℝ (closedBall 0 δ) (φ x) ∧
          ∀ z ∈ closedBall (0 : ℂ) δ, ContDiffAt ℝ 2 (φ x) z ∧
            ∀ v ≠ 0, 0 < Hessian (φ x) z v v) ∧
        φ 0 0 = 0 ∧ (∀ z ∈ closedBall (0 : ℂ) δ, z ≠ 0 → 0 < φ 0 z) ∧
        ∀ z ∈ sphere (0 : ℂ) δ, 0 < φ 0 z := by
  obtain ⟨F,A,h,P,G,R,_,tangent,form,_,dp,zp,zg,gp,pg,third,graph,side⟩ :=
    lemma_2_3_9 dim reg
  obtain ⟨v,tv,hv⟩ := pos
  obtain ⟨⟨x,w⟩,rfl⟩ := F.surjective v
  have zero : w = 0 := (tangent (x,w)).mp tv
  subst w
  obtain ⟨T,normalized⟩ := normalizeLeviMatrix h
  obtain ⟨z,rfl⟩ := T.surjective x
  have sum : 0 < signedSquares h.eigenvalues z := by
    rw [← normalized,form]
    exact hv
  obtain ⟨i,positive⟩ : ∃ i, 0 < h.eigenvalues i := by
    by_contra! all
    have empty : (Finset.univ.filter fun i => 0 < h.eigenvalues i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ => (all i).not_gt
    rw [signedSquares,empty,Finset.sum_empty,zero_sub] at sum
    exact (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)).not_gt sum
  exact ⟨P,G,h.eigenvalues,i,R,dp,zp,zg,gp,pg,positive,third,
    graph.and (side _ (negativeSide reg)),lewyControl _ third positive⟩

abbrev PositiveLeviNormalSlice := @p126_l26

-- Page 127. The parameter t moves only the selected axial coordinate.
-- The centre x may move as well, so this includes every nearby
-- transverse slice, by setting its axial coordinate to zero.
def slicePoint (i : Fin n) (x : Space n × ℂ) (t : ℂ) : Space n × ℂ :=
  (x.1 + (lewyAxis i t).1,x.2)

theorem p127_l42 {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] {M : Set X} {p : X} {r : X → ℝ}
    (dim : Module.finrank ℂ X = n + 1) (reg : p054_l20 ∞ M p r)
    (pos : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) :
    ∃ (P : Space n × ℂ → X) (G : X → Space n × ℂ) (i : Fin n) (d : ℝ),
      Differentiable ℂ P ∧ P 0 = p ∧ G p = 0 ∧ (∀ᶠ x in 𝓝 0, G (P x) = x) ∧
      (∀ᶠ y in 𝓝 p, P (G y) = y ∧ DifferentiableAt ℂ G y) ∧ 0 < d ∧
      ∀ x ∈ ball (0 : Space n × ℂ) d, ∀ c ∈ Ioc (0 : ℝ) d,
        let Δ := {t ∈ ball (0 : ℂ) c | r (P (slicePoint i x t)) < 0}
        IsOpen Δ ∧ Convex ℝ Δ ∧ (Δ.Nonempty → IsSimplyConnected Δ) := by
  obtain ⟨P,G,signs,i,R,dp,zp,zg,gp,pg,_,_,chart,δ,hδ,uniform,_⟩ := p126_l26 dim reg pos
  let L (w : (Space n × ℂ) × ℂ) := slicePoint i w.1 w.2
  have cont : Continuous L := by unfold L slicePoint; fun_prop
  have tend : Tendsto L (𝓝 0) (𝓝 0) := by
    have h : L 0 = 0 := by
      change ((0 : Space n) + (lewyAxis i 0).1,(0:ℂ)) = 0
      rw [map_zero,zero_add]
      rfl
    simpa only [h] using cont.continuousAt (x := 0) |>.tendsto
  obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp (tend.eventually chart)
  let d := min ε δ
  refine ⟨P,G,i,d,dp,zp,zg,gp,pg,lt_min hε hδ,?_⟩
  intro x hx c hc Δ
  let φ := lewySlice signs R i x
  obtain ⟨strict,smooth⟩ := uniform x (ball_subset_ball (min_le_right _ _) hx)
  have sub : ball (0 : ℂ) c ⊆ closedBall 0 δ :=
    (ball_subset_ball (hc.2.trans (min_le_right _ _))).trans ball_subset_closedBall
  have eq : Δ = {t ∈ ball (0 : ℂ) c | φ t < 0} := by
    ext t
    refine and_congr_right fun ht => ?_
    have pair : (x,t) ∈ ball (0 : (Space n × ℂ) × ℂ) ε := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt ((mem_ball.mp hx).trans_le (min_le_left _ _))
        ((mem_ball.mp ht).trans_le (hc.2.trans (min_le_left _ _)))
    have eq : ((x.1,x.2.re) + lewyAxis i t) =
        ((L (x,t)).1,(L (x,t)).2.re) := by
      apply Prod.ext
      · rfl
      · change x.2.re + 0 = x.2.re
        rw [add_zero]
    unfold φ lewySlice
    rw [eq,sub_neg]
    exact (small pair).2
  have slope := strict.subset sub (convex_ball _ _)
  have convex : Convex ℝ Δ := by
    rw [eq]
    exact slope.convex_lt _
  refine ⟨?_,convex,fun hit => ?_⟩
  · rw [eq]
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact inter_mem (isOpen_ball.mem_nhds ht.1)
      ((smooth _ (sub ht.1)).1.continuousAt.eventually (gt_mem_nhds ht.2))
  · letI := convex.contractibleSpace hit
    exact (inferInstance : SimplyConnectedSpace Δ)

abbrev SimplyConnectedLeviSlices := @p127_l42

end NormalSlices

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
