import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.BoundaryExamples
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.SmoothDivision

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : Set E} {p : E} {r : E → ℝ}

-- The horizontal space is the tangent plane, with its induced Euclidean
-- metric. The last coordinate measures signed distance along the unit normal.
def normalCoordinates (p n : E) (H : Submodule ℝ E) (z : H × ℝ) :=
  p + (z.1 : E) + z.2 • n

private lemma inwardFrame (h : p054_l20 ∞ M p r) :
    ∃ n : E, ‖n‖ = 1 ∧ fderiv ℝ r p n < 0 ∧
      (∀ v ∈ definition_2_2_3 r p, ⟪n,v⟫ = 0) ∧
      Function.Bijective (normalCoordinates p n (definition_2_2_3 r p)) := by
  obtain ⟨dr,ne,_,_⟩ := local_data h
  let n := -positiveNormal r p
  let L := fderiv ℝ r p
  let H := definition_2_2_3 r p
  have nz : gradient r p ≠ 0 := fun e => ne (by rw [← toDual_gradient,e,map_zero])
  have pos := norm_pos_iff.mpr nz
  have unit : ‖n‖ = 1 := by simp [n,positiveNormal,norm_smul,pos.ne']
  have neg : L n < 0 := by
    unfold L n positiveNormal
    rw [← inner_gradient_left,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (by positivity)
  have perp (v : E) (hv : v ∈ H) : ⟪n,v⟫ = 0 := by
    change fderiv ℝ r p v = 0 at hv
    simp [n,positiveNormal,real_inner_smul_left,inner_gradient_left,hv]
  refine ⟨n,unit,neg,perp,?_,?_⟩
  · rintro ⟨x,t⟩ ⟨y,s⟩ e
    change p + (x:E) + t • n = p + (y:E) + s • n at e
    have b := congrArg L e
    have X : L (x:E) = 0 := x.property
    have Y : L (y:E) = 0 := y.property
    simp only [map_add,map_smul,smul_eq_mul,X,Y,add_zero,add_right_inj] at b
    have ts := mul_right_cancel₀ neg.ne b
    subst s
    exact Prod.ext (Subtype.ext (add_left_cancel (add_right_cancel e))) rfl
  intro q
  let t := L (q-p) / L n
  have m : q-p-t • n ∈ H := by
    change L _ = 0
    rw [map_sub,map_smul,smul_eq_mul,show t * L n = _ from div_mul_cancel₀ (L (q-p)) neg.ne,sub_self]
  exact ⟨(⟨_,m⟩,t),by change p + (q-p-t • n) + t • n = q; abel⟩

-- Strict differentiability compares two nearby points on the same
-- vertical line, uniformly in the horizontal coordinate.
omit [CompleteSpace E] in
private lemma verticalSign {n : E} (unit : ‖n‖ = 1)
    (d : ContDiffAt ℝ ∞ r p) (neg : fderiv ℝ r p n < 0) :
    ∀ᶠ z : E × ℝ in 𝓝 (p,0), r z.1 = 0 →
      (r (z.1 + z.2 • n) < 0 ↔ 0 < z.2) ∧
      (r (z.1 + z.2 • n) = 0 ↔ z.2 = 0) := by
  let L := fderiv ℝ r p
  have N : L n < 0 := neg
  have e : Tendsto (fun z : E × ℝ => (z.1 + z.2 • n,z.1)) (𝓝 (p,0)) (𝓝 (p,p)) := by
    simpa using (show Continuous (fun z : E × ℝ => (z.1 + z.2 • n,z.1)) by fun_prop).tendsto (p,0)
  have s : HasStrictFDerivAt r L p := d.hasStrictFDerivAt (by simp)
  filter_upwards [e.eventually (s.isLittleO.def (by linarith : 0 < -L n/2))] with z hz
  intro rz
  simp only [rz,sub_zero,add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,unit,
    mul_one,Real.norm_eq_abs] at hz
  rcases lt_trichotomy z.2 0 with k|k|k
  · rw [abs_of_neg k] at hz
    have b := (abs_le.mp hz).1
    have u : 0 < r (z.1 + z.2 • n) := by nlinarith [mul_pos_of_neg_of_neg k N]
    simp [k.ne,k.not_gt,u.ne',u.not_gt]
  · simp [k,rz]
  rw [abs_of_pos k] at hz
  have b := (abs_le.mp hz).2
  have u : r (z.1 + z.2 • n) < 0 := by nlinarith [mul_neg_of_pos_of_neg k N]
  simp [k,k.ne',u,u.ne]

-- 60:29–61:60 Translate by p and take the inward normal as the last
-- axis. The implicit chart leaves horizontal coordinates fixed.
theorem proposition_2_2_9 (h : p054_l20 ∞ M p r) :
    let H := definition_2_2_3 r p
    ∃ (n : E) (φ : H → ℝ), ‖n‖ = 1 ∧ (∀ v ∈ H, ⟪n,v⟫ = 0) ∧
      Function.Bijective (normalCoordinates p n H) ∧ fderiv ℝ r p n < 0 ∧
      (∀ᶠ x in 𝓝 (0:H), ContDiffAt ℝ ∞ φ x) ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ᶠ z : H × ℝ in 𝓝 (0,0),
        (normalCoordinates p n H z ∈ M ↔ z.2 = φ z.1) ∧
        (r (normalCoordinates p n H z) < 0 ↔ φ z.1 < z.2) := by
  intro H
  obtain ⟨n,unit,neg,perp,bij⟩ := inwardFrame h
  obtain ⟨dr,_,_,localEq⟩ := local_data h
  let L := fderiv ℝ r p
  have nz : L n ≠ 0 := neg.ne
  let u := (L n)⁻¹ • n
  have hu : L u = 1 := by simp [u,nz]
  obtain ⟨B,bp,sm,imp⟩ := implicitLevelChart h u hu
  let ι := H.subtypeL
  let A (x : H) := p + ι x
  have ca : ContDiff ℝ ∞ A := contDiff_const.add ι.contDiff
  have ap : A 0 = p := by simp [A]
  have lim : Tendsto A (𝓝 0) (𝓝 p) := ap ▸ ca.continuous.tendsto 0
  let φ (x : H) := L (B (A x)-p) / L n
  have z : φ 0 = 0 := by simp [φ,ap,bp]
  have smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x := by
    filter_upwards [lim.eventually sm] with x hx
    have b : ContDiffAt ℝ ∞ (fun y => B (A y)) x := hx.comp x ca.contDiffAt
    unfold φ
    simp only [div_eq_mul_inv]
    exact (L.contDiff.contDiffAt.comp x (b.sub contDiffAt_const)).mul contDiffAt_const
  let F (x : H) := A x + φ x • n
  have fp : F 0 = p := by simp [F,z,ap]
  have zero : ∀ᶠ x in 𝓝 0, r (F x) = 0 := by
    have b : Tendsto (fun x => B (A x)) (𝓝 0) (𝓝 p) := by
      simpa only [bp,Function.comp_def] using sm.self_of_nhds.continuousAt.tendsto.comp lim
    filter_upwards [lim.eventually imp,b.eventually localEq] with x hx he
    have hor : L (ι x) = 0 := x.property
    have proj : A x - fderiv ℝ r p (A x-p) • u = A x := by
      change A x - L (A x-p) • u = A x
      simp [A,hor]
    rw [proj] at hx
    obtain ⟨_,m,t,e⟩ := hx
    have eq : φ x = t * (L n)⁻¹ := by
      unfold φ
      rw [e,add_sub_right_comm,show A x-p = ι x by simp [A],map_add,hor,
        map_smul,hu,smul_eq_mul,mul_one,zero_add,div_eq_mul_inv]
    have Hx : F x = B (A x) := by rw [e]; simp only [F,eq,u,mul_smul]
    rw [Hx]
    exact he.mp m
  -- Differentiating r(x,φ(x)) = 0 annihilates all horizontal components.
  have df : HasFDerivAt F (ι + (fderiv ℝ φ 0).smulRight n) 0 :=
    (ι.hasFDerivAt.const_add p).add
      ((smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.smul_const n)
  have flat : fderiv ℝ φ 0 = 0 := by
    have dd : HasFDerivAt r L (F 0) := by rw [fp]; exact (dr.differentiableAt (by simp)).hasFDerivAt
    have eq : L.comp (ι + (fderiv ℝ φ 0).smulRight n) = 0 :=
      (dd.comp 0 df).unique ((hasFDerivAt_const (0:ℝ) (0:H)).congr_of_eventuallyEq
        (show r ∘ F =ᶠ[𝓝 0] (fun _ => 0) from zero))
    ext x
    have hx : L (ι x) = 0 := x.property
    have w := DFunLike.congr_fun eq x
    simpa [ContinuousLinearMap.smulRight_apply,hx,nz] using w
  refine ⟨n,φ,unit,perp,bij,neg,smooth,z,flat,?_⟩
  have a : Tendsto (normalCoordinates p n H) (𝓝 (0,0)) (𝓝 p) := by
    change Tendsto (fun z : H × ℝ => A z.1 + z.2 • n) _ _
    simpa [ap] using (show Continuous (fun z : H × ℝ => A z.1 + z.2 • n) by
      exact (ca.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)).tendsto (0,0)
  have b : Tendsto (fun z : H × ℝ => (F z.1,z.2 - φ z.1)) (𝓝 (0,0)) (𝓝 (p,0)) := by
    have l : Tendsto F (𝓝 0) (𝓝 p) := fp ▸ df.continuousAt.tendsto
    have g : Tendsto φ (𝓝 0) (𝓝 0) := z ▸ smooth.self_of_nhds.continuousAt.tendsto
    simpa [Function.comp_def] using
      (l.comp (continuous_fst.tendsto ((0:H),(0:ℝ)))).prodMk_nhds
        ((continuous_snd.tendsto ((0:H),(0:ℝ))).sub (g.comp (continuous_fst.tendsto (0,0))))
  filter_upwards [a.eventually localEq,b.eventually (verticalSign unit dr neg),
    (continuous_fst.tendsto ((0:H),(0:ℝ))).eventually zero] with w hw hs hh
  have e : F w.1 + (w.2 - φ w.1) • n = normalCoordinates p n H w := by
    change A w.1 + φ w.1 • n + _ = A w.1 + w.2 • n
    rw [sub_smul]
    abel
  obtain ⟨s,q⟩ := hs hh
  rw [e,sub_pos] at s
  rw [e,sub_eq_zero] at q
  exact ⟨hw.trans q,s⟩

abbrev OrthogonalGraph := @proposition_2_2_9

-- For r negative on the domain, the preceding sign statement gives
-- precisely the epigraph in Figure 2.6.
theorem orientedGraph {U : Set E} (h : oriented ∞ U p r) :
    let H := definition_2_2_3 r p
    ∃ (n : E) (φ : H → ℝ), ‖n‖ = 1 ∧ (∀ v ∈ H, ⟪n,v⟫ = 0) ∧
      Function.Bijective (normalCoordinates p n H) ∧
      (∀ᶠ x in 𝓝 (0:H), ContDiffAt ℝ ∞ φ x) ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ᶠ z : H × ℝ in 𝓝 (0,0),
        (normalCoordinates p n H z ∈ frontier U ↔ z.2 = φ z.1) ∧
        (normalCoordinates p n H z ∈ U ↔ φ z.1 < z.2) := by
  intro H
  obtain ⟨n,φ,u,o,b,_,s,z,d,q⟩ := proposition_2_2_9 h.1
  refine ⟨n,φ,u,o,b,s,z,d,?_⟩
  have c : Continuous (normalCoordinates p n H) :=
    (continuous_const.add (H.subtypeL.continuous.comp continuous_fst)).add
      (continuous_snd.smul continuous_const)
  have lim : Tendsto (normalCoordinates p n H) (𝓝 (0,0)) (𝓝 p) := by
    simpa [normalCoordinates] using c.tendsto (0,0)
  filter_upwards [q,lim.eventually h.2] with x hx hU
  exact ⟨hx.1,hU.1.trans hx.2⟩

section Quadratic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- pp. 61–62. Subtract the three Taylor terms and check every jet of the error.
theorem taylorSecondOrder (φ : X → ℝ) (sm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x) :
    ∃ R : X → ℝ, p060_l26 3 R 0 ∧
        ∀ x, φ x = φ 0 + fderiv ℝ φ 0 x + p058_l58 φ 0 x x / 2 + R x := by
  let B := p058_l58 φ 0
  let Q (x : X) := B x x / 2
  let R (x : X) := φ x - (φ 0 + fderiv ℝ φ 0 x + Q x)
  have s2 : ContDiffAt ℝ 2 φ 0 := sm.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)
  have symmB (v w : X) : B v w = B w v :=
    s2.isSymmSndFDerivAt (by simp) v w
  have rate (x : X) : HasFDerivAt Q (B x) x := by
    have d := (B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_smul (2:ℝ)⁻¹
    convert! d using 1
    · funext y; simp [Q,div_eq_mul_inv,mul_comm]
    ext v
    simp [symmB v x]
    ring
  have dr : fderiv ℝ R =ᶠ[𝓝 0] fun x => fderiv ℝ φ x - (fderiv ℝ φ 0 + B x) := by
    filter_upwards [sm] with x sx using
      ((sx.differentiableAt (by simp)).hasFDerivAt.sub
        (((fderiv ℝ φ 0).hasFDerivAt.const_add (φ 0)).add (rate x))).fderiv
  have dR : fderiv ℝ R 0 = 0 := by simp [dr.self_of_nhds]
  have ddR : fderiv ℝ (fderiv ℝ R) 0 = 0 := by
    have dφ : HasFDerivAt (fderiv ℝ φ) B 0 :=
      ((sm.self_of_nhds.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)).hasFDerivAt
    erw [dr.fderiv_eq,(dφ.sub (B.hasFDerivAt.const_add _)).fderiv,sub_self]
  refine ⟨R,⟨sm.self_of_nhds.sub (by unfold Q; fun_prop),?_⟩,fun x => ?_⟩
  · intro j hj
    ext m
    interval_cases j
    · simp [iteratedFDeriv_zero_apply,R,Q]
    · simp [iteratedFDeriv_one_apply,dR]
    · simp [iteratedFDeriv_two_apply,ddR]
  · simp [R,Q,B]

theorem p061_l61 (φ : X → ℝ) (sm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x)
    (z : φ 0 = 0) (flat : fderiv ℝ φ 0 = 0) :
    ∃ R : X → ℝ, p060_l26 3 R 0 ∧ ∀ x, φ x = p058_l58 φ 0 x x / 2 + R x := by
  simpa [z,flat] using taylorSecondOrder φ sm
abbrev GraphTaylorExpansion := @p061_l61
end Quadratic

-- Differentiate r(x,φ(x)) = 0 again. Along the tangent space the two
-- Hessians differ by just the positive factor -∂r/∂y.
omit [CompleteSpace E] in
private lemma horizontalBlock (h : p054_l20 ∞ M p r) (n : E)
    (φ : definition_2_2_3 r p → ℝ)
    (sm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x)
    (z : φ 0 = 0) (flat : fderiv ℝ φ 0 = 0)
    (graph : ∀ᶠ x : definition_2_2_3 r p in 𝓝 0, p + (x : E) + φ x • n ∈ M)
    (v w : definition_2_2_3 r p) :
    p058_l58 r p v w = -(fderiv ℝ r p n) * p058_l58 φ 0 v w := by
  let H := definition_2_2_3 r p
  let ι := H.subtypeL
  let F (x : H) := p + ι x + φ x • n
  have fp : F 0 = p := by simp [F,z]
  have df (x : H) (d : ContDiffAt ℝ ∞ φ x) :
      HasFDerivAt F (ι + (fderiv ℝ φ x).smulRight n) x :=
    (ι.hasFDerivAt.const_add p).add ((d.differentiableAt (by simp)).hasFDerivAt.smul_const n)
  have df0 : HasFDerivAt F ι 0 := by simpa [flat] using df 0 sm.self_of_nhds
  have lim : Tendsto F (𝓝 0) (𝓝 p) := fp ▸ df0.continuousAt.tendsto
  obtain ⟨dr,_,_,eq⟩ := local_data h
  have zero : r ∘ F =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [graph,lim.eventually eq] with x hx e using e.mp hx
  let W (x : H) := ι w + (fderiv ℝ φ x w) • n
  have vanish : (fun x => fderiv ℝ r (F x) (W x)) =ᶠ[𝓝 0] (fun _ => 0) := by
    obtain ⟨_,V,hV,o,c,_⟩ := h
    filter_upwards [sm,lim.eventually hV,eventually_eventually_nhds.mpr zero] with x sx hx ex
    have ds := ((c.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have e := (ds.comp x (df x sx)).unique
      ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq ex)
    exact DFunLike.congr_fun e w
  have dd : ContDiffAt ℝ 1 (fderiv ℝ r) (F 0) := by
    rw [fp]; exact dr.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have dφ : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 :=
    sm.self_of_nhds.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have a := (dd.differentiableAt (by simp)).hasFDerivAt.comp 0 df0
  have b := (((dφ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w (0:H))).smul_const n).const_add (ι w)
  have e := (a.clm_apply b).unique
    ((hasFDerivAt_const (0:ℝ) (0:H)).congr_of_eventuallyEq vanish)
  have ev := DFunLike.congr_fun e v
  simp [fp,flat,ContinuousLinearMap.smulRight_apply] at ev
  unfold p058_l58
  change fderiv ℝ (fderiv ℝ r) p (ι v) (ι w) = _
  linarith

-- Exercise 2.2.9, p. 62. The positive semidefinite and positive definite
-- tests are the same computation, with the latter excluding zero vectors.
theorem exercise_2_2_9 {U : Set E} (dom : p054_l25 U) (h : oriented ∞ U p r)
    (n : E) (neg : fderiv ℝ r p n < 0) (φ : definition_2_2_3 r p → ℝ)
    (sm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x)
    (z : φ 0 = 0) (flat : fderiv ℝ φ 0 = 0)
    (chart : ∀ᶠ a : definition_2_2_3 r p × ℝ in 𝓝 (0,0),
      normalCoordinates p n (definition_2_2_3 r p) a ∈ frontier U ↔ a.2 = φ a.1)
    (strong : Bool) :
    definition_2_2_7 strong U p ↔ ∀ v ≠ 0, test strong (p058_l58 φ 0 v v) := by
  let H := definition_2_2_3 r p
  have lim : Tendsto (fun x : H => (x,φ x)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [z,id_eq,H] using tendsto_id.prodMk_nhds sm.self_of_nhds.continuousAt.tendsto
  have block := horizontalBlock h.1 n φ sm z flat
    ((lim.eventually chart).mono fun _ e => e.mpr rfl)
  constructor
  · rintro ⟨_,s,k,c⟩ v ne
    have hv := (exercise_2_2_4 k h strong).mp c v v.property
      (fun e => ne (Subtype.ext e))
    rwa [block v v,scale_test (neg_pos.mpr neg)] at hv
  · intro t
    refine ⟨dom,r,h,fun v hv ne => ?_⟩
    let w : H := ⟨v,hv⟩
    change test strong (p058_l58 r p w w)
    rw [block w w,scale_test (neg_pos.mpr neg)]
    exact t w (fun e => ne (congrArg Subtype.val e))
abbrev GraphConvexityTest := @exercise_2_2_9

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
end
