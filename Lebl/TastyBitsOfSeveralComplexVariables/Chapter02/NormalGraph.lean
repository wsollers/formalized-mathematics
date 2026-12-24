import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.BoundaryExamples
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.SmoothDivision
import Mathlib.LinearAlgebra.QuadraticForm.Real

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter InnerProductSpace Metric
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
section HorizontalGraph
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {N : Set Y} {a : Y} {s : Y → ℝ}

private lemma verticalSign {n : Y} (unit : ‖n‖ = 1)
    (d : ContDiffAt ℝ ∞ s a) (neg : fderiv ℝ s a n < 0) :
    ∀ᶠ z : Y × ℝ in 𝓝 (a,0), s z.1 = 0 →
      (s (z.1 + z.2 • n) < 0 ↔ 0 < z.2) ∧
      (s (z.1 + z.2 • n) = 0 ↔ z.2 = 0) := by
  let L := fderiv ℝ s a
  have N : L n < 0 := neg
  have e : Tendsto (fun z : Y × ℝ => (z.1 + z.2 • n,z.1)) (𝓝 (a,0)) (𝓝 (a,a)) := by
    simpa using (show Continuous (fun z : Y × ℝ => (z.1 + z.2 • n,z.1)) by fun_prop).tendsto (a,0)
  have strict : HasStrictFDerivAt s L a := d.hasStrictFDerivAt (by simp)
  filter_upwards [e.eventually (strict.isLittleO.def (by linarith : 0 < -L n/2))] with z hz
  intro rz
  simp only [rz,sub_zero,add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,unit,
    mul_one,Real.norm_eq_abs] at hz
  rcases lt_trichotomy z.2 0 with k|k|k
  · rw [abs_of_neg k] at hz
    have b := (abs_le.mp hz).1
    have u : 0 < s (z.1 + z.2 • n) := by nlinarith [mul_pos_of_neg_of_neg k N]
    simp [k.ne,k.not_gt,u.ne',u.not_gt]
  · simp [k,rz]
  rw [abs_of_pos k] at hz
  have b := (abs_le.mp hz).2
  have u : s (z.1 + z.2 • n) < 0 := by nlinarith [mul_neg_of_pos_of_neg k N]
  simp [k,k.ne',u,u.ne]

-- The horizontal coordinates may be any linear parametrization of
-- tangent directions. This also covers complex product coordinates.
private lemma graphAlong [CompleteSpace Y] {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (h : p054_l20 ∞ N a s) {n : Y} (unit : ‖n‖ = 1)
    (neg : fderiv ℝ s a n < 0) (ι : H →L[ℝ] Y) (horizontal : ∀ x, fderiv ℝ s a (ι x) = 0) :
    ∃ φ : H → ℝ,
      (∀ᶠ x in 𝓝 (0:H), ContDiffAt ℝ ∞ φ x) ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ᶠ z : H × ℝ in 𝓝 (0,0),
        (a + ι z.1 + z.2 • n ∈ N ↔ z.2 = φ z.1) ∧
        (s (a + ι z.1 + z.2 • n) < 0 ↔ φ z.1 < z.2) := by
  obtain ⟨dr,_,_,localEq⟩ := local_data h
  let L := fderiv ℝ s a
  have nz : L n ≠ 0 := neg.ne
  let u := (L n)⁻¹ • n
  have hu : L u = 1 := by simp [u,nz]
  obtain ⟨B,bp,sm,imp⟩ := implicitLevelChart h u hu
  let A (x : H) := a + ι x
  have ca : ContDiff ℝ ∞ A := contDiff_const.add ι.contDiff
  have ap : A 0 = a := by simp [A]
  have lim : Tendsto A (𝓝 0) (𝓝 a) := ap ▸ ca.continuous.tendsto 0
  let φ (x : H) := L (B (A x)-a) / L n
  have z : φ 0 = 0 := by simp [φ,ap,bp]
  have smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x := by
    filter_upwards [lim.eventually sm] with x hx
    have b : ContDiffAt ℝ ∞ (fun y => B (A y)) x := hx.comp x ca.contDiffAt
    unfold φ
    simp only [div_eq_mul_inv]
    exact (L.contDiff.contDiffAt.comp x (b.sub contDiffAt_const)).mul contDiffAt_const
  let F (x : H) := A x + φ x • n
  have fp : F 0 = a := by simp [F,z,ap]
  have zero : ∀ᶠ x in 𝓝 0, s (F x) = 0 := by
    have b : Tendsto (fun x => B (A x)) (𝓝 0) (𝓝 a) := by
      simpa only [bp,Function.comp_def] using sm.self_of_nhds.continuousAt.tendsto.comp lim
    filter_upwards [lim.eventually imp,b.eventually localEq] with x hx he
    have hor : L (ι x) = 0 := horizontal x
    have proj : A x - fderiv ℝ s a (A x-a) • u = A x := by
      change A x - L (A x-a) • u = A x
      simp [A,hor]
    rw [proj] at hx
    obtain ⟨_,m,t,e⟩ := hx
    have eq : φ x = t * (L n)⁻¹ := by
      unfold φ
      rw [e,add_sub_right_comm,show A x-a = ι x by simp [A],map_add,hor,
        map_smul,hu,smul_eq_mul,mul_one,zero_add,div_eq_mul_inv]
    have Hx : F x = B (A x) := by rw [e]; simp only [F,eq,u,mul_smul]
    rw [Hx]
    exact he.mp m
  -- Differentiating s(x,φ(x)) = 0 annihilates all horizontal components.
  have df : HasFDerivAt F (ι + (fderiv ℝ φ 0).smulRight n) 0 :=
    (ι.hasFDerivAt.const_add a).add
      ((smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.smul_const n)
  have flat : fderiv ℝ φ 0 = 0 := by
    have dd : HasFDerivAt s L (F 0) := by rw [fp]; exact (dr.differentiableAt (by simp)).hasFDerivAt
    have eq : L.comp (ι + (fderiv ℝ φ 0).smulRight n) = 0 :=
      (dd.comp 0 df).unique ((hasFDerivAt_const (0:ℝ) (0:H)).congr_of_eventuallyEq
        (show s ∘ F =ᶠ[𝓝 0] (fun _ => 0) from zero))
    ext x
    have hx : L (ι x) = 0 := horizontal x
    have w := DFunLike.congr_fun eq x
    simpa [ContinuousLinearMap.smulRight_apply,hx,nz] using w
  refine ⟨φ,smooth,z,flat,?_⟩
  have toPoint : Tendsto (fun z : H × ℝ => a + ι z.1 + z.2 • n) (𝓝 (0,0)) (𝓝 a) := by
    change Tendsto (fun z : H × ℝ => A z.1 + z.2 • n) _ _
    simpa [ap] using (show Continuous (fun z : H × ℝ => A z.1 + z.2 • n) by
      exact (ca.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)).tendsto (0,0)
  have b : Tendsto (fun z : H × ℝ => (F z.1,z.2 - φ z.1)) (𝓝 (0,0)) (𝓝 (a,0)) := by
    have l : Tendsto F (𝓝 0) (𝓝 a) := fp ▸ df.continuousAt.tendsto
    have g : Tendsto φ (𝓝 0) (𝓝 0) := z ▸ smooth.self_of_nhds.continuousAt.tendsto
    simpa [Function.comp_def] using
      (l.comp (continuous_fst.tendsto ((0:H),(0:ℝ)))).prodMk_nhds
        ((continuous_snd.tendsto ((0:H),(0:ℝ))).sub (g.comp (continuous_fst.tendsto (0,0))))
  filter_upwards [toPoint.eventually localEq,b.eventually (verticalSign unit dr neg),
    (continuous_fst.tendsto ((0:H),(0:ℝ))).eventually zero] with w hw hs hh
  have e : F w.1 + (w.2 - φ w.1) • n = a + ι w.1 + w.2 • n := by
    change A w.1 + φ w.1 • n + _ = A w.1 + w.2 • n
    rw [sub_smul]
    abel
  obtain ⟨s,q⟩ := hs hh
  rw [e,sub_pos] at s
  rw [e,sub_eq_zero] at q
  exact ⟨hw.trans q,s⟩

end HorizontalGraph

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
  obtain ⟨φ,sm,z,flat,chart⟩ := graphAlong h unit neg H.subtypeL (fun x => x.property)
  exact ⟨n,φ,unit,perp,bij,neg,sm,z,flat,chart⟩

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

-- Differentiate the level equation again at any point of the graph.
-- Away from the origin its tangent vectors may have a vertical component.
private lemma graphHessianAt {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Set Y} {r : Y → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p n : Y) (ι : X →L[ℝ] Y) (φ : X → ℝ) (a : X)
    (sm : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ φ x)
    (graph : ∀ᶠ x in 𝓝 a, p + ι x + φ x • n ∈ M)
    (h : p054_l20 ∞ M (p + ι a + φ a • n) r) :
    let q := p + ι a + φ a • n
    let D := ι + (fderiv ℝ φ a).smulRight n
    (∀ v, D v ∈ definition_2_2_3 r q) ∧
    ∀ v w, p058_l58 r q (D v) (D w) = -(fderiv ℝ r q n) * p058_l58 φ a v w := by
  let F (x : X) := p + ι x + φ x • n
  let D (x : X) := ι + (fderiv ℝ φ x).smulRight n
  have df (x : X) (d : ContDiffAt ℝ ∞ φ x) : HasFDerivAt F (D x) x :=
    (ι.hasFDerivAt.const_add p).add ((d.differentiableAt (by simp)).hasFDerivAt.smul_const n)
  have da := df a sm.self_of_nhds
  have lim := da.continuousAt.tendsto
  obtain ⟨dr,_,_,eq⟩ := local_data h
  have zero : r ∘ F =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [graph,lim.eventually eq] with x hx e using e.mp hx
  constructor
  · intro v
    have d : DifferentiableAt ℝ r (F a) := dr.differentiableAt (by simp)
    have e := (d.hasFDerivAt.comp a da).unique
      ((hasFDerivAt_const (0:ℝ) a).congr_of_eventuallyEq zero)
    exact DFunLike.congr_fun e v
  intro v w
  let W (x : X) := ι w + (fderiv ℝ φ x w) • n
  have vanish : (fun x => fderiv ℝ r (F x) (W x)) =ᶠ[𝓝 a] (fun _ => 0) := by
    obtain ⟨_,V,hV,o,c,_⟩ := h
    filter_upwards [sm,lim.eventually hV,eventually_eventually_nhds.mpr zero] with x sx hx ex
    have ds := ((c.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have e := (ds.comp x (df x sx)).unique
      ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq ex)
    exact DFunLike.congr_fun e w
  have dd : ContDiffAt ℝ 1 (fderiv ℝ r) (F a) := by
    exact dr.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have dφ : ContDiffAt ℝ 1 (fderiv ℝ φ) a :=
    sm.self_of_nhds.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have dR := (dd.differentiableAt (by simp)).hasFDerivAt.comp a da
  have b := (((dφ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w a)).smul_const n).const_add (ι w)
  have e := (dR.clm_apply b).unique
    ((hasFDerivAt_const (0:ℝ) a).congr_of_eventuallyEq vanish)
  have ev := DFunLike.congr_fun e v
  change p058_l58 r (F a) (D a v) (D a w) = -(fderiv ℝ r (F a) n) * p058_l58 φ a v w
  simp [D,p058_l58,ContinuousLinearMap.smulRight_apply] at ev ⊢
  linarith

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
  have hp : p054_l20 ∞ M (F 0) r := fp.symm ▸ h
  have k := (graphHessianAt p n ι φ 0 sm graph hp).2 v w
  change p058_l58 r (F 0) _ _ = -(fderiv ℝ r (F 0) n) * _ at k
  simpa [fp,flat,ι] using k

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

section AffineGraph
open QuadraticMap

-- In a signed diagonalization of a positive definite quadratic form,
-- evaluation on the coordinate axes forces every sign to be +1.
private lemma positiveSquares {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (Q : QuadraticForm ℝ X)
    (positive : ∀ x ≠ 0, 0 < Q x) :
    Nonempty (Q.IsometryEquiv
      (weightedSumSquares ℝ (fun _ : Fin (Module.finrank ℝ X) => (1 : ℝ)))) := by
  obtain ⟨w,sign,⟨T⟩⟩ := QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared Q
  have one : w = fun _ => 1 := by
    funext i
    let e : Fin (Module.finrank ℝ X) → ℝ := Pi.single i 1
    have ne : e ≠ 0 := fun h => by simpa [e] using congrFun h i
    have pos := positive (T.symm e) (by
      change T.toLinearEquiv.symm e ≠ 0
      exact (map_ne_zero_iff T.toLinearEquiv.symm T.toLinearEquiv.symm.injective).mpr ne)
    rw [T.symm.map_app] at pos
    have value : weightedSumSquares ℝ w e = w i := by
      rw [weightedSumSquares_apply,Finset.sum_eq_single i]
      · simp [e]
      · intro j _ h
        simp [e,Pi.single_eq_of_ne h]
      · simp
    rw [value] at pos
    rcases sign i with a|b|c
    · linarith
    · exact (pos.ne' b).elim
    · exact c
  rw [one] at T
  exact ⟨T⟩

private lemma normalizeHessian {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (B : X →L[ℝ] X →L[ℝ] ℝ)
    (positive : ∀ x ≠ 0, 0 < B x x) :
    ∃ T : X ≃L[ℝ] X, ∀ x, B (T x) (T x) / 2 = ‖x‖^2 := by
  let Q := (2 : ℝ)⁻¹ • B.toBilinForm.toQuadraticMap
  have formula (x : X) : Q x = B x x / 2 := by
    change (2 : ℝ)⁻¹ * B x x = _
    ring
  obtain ⟨A⟩ := positiveSquares Q (fun x hx => by rw [formula]; exact half_pos (positive x hx))
  let G : LinearMap.BilinForm ℝ X := innerₗ X
  let N : QuadraticForm ℝ X := G.toQuadraticMap
  have norm (x : X) : N x = ‖x‖^2 := real_inner_self_eq_norm_sq x
  obtain ⟨C⟩ := positiveSquares N (fun x hx => by
    rw [norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx))
  let T := C.trans A.symm
  refine ⟨T.toLinearEquiv.toContinuousLinearEquiv,fun x => ?_⟩
  rw [← formula,← norm]
  exact T.map_app x

-- Exercise 2.2.11 (supplied proof). The inverse affine chart is
-- z ↦ p + L z. Only the horizontal variables need rescaling.
theorem exercise_2_2_11 [FiniteDimensional ℝ E] {U : Set E}
    (strong : definition_2_2_7 true U p) :
    ∃ (H : Submodule ℝ E) (L : (H × ℝ) ≃L[ℝ] E) (R : H → ℝ),
      p060_l26 3 R 0 ∧ ∀ᶠ z : H × ℝ in 𝓝 (0,0),
        (p + L z ∈ frontier U ↔ z.2 = ‖z.1‖^2 + R z.1) ∧
        (p + L z ∈ U ↔ ‖z.1‖^2 + R z.1 < z.2) := by
  obtain ⟨r,h,_⟩ := strong.2
  let H := definition_2_2_3 r p
  obtain ⟨n,φ,_,_,bij,negative,smooth,zero,flat,chart⟩ := proposition_2_2_9 h.1
  have positive := (exercise_2_2_9 strong.1 h n negative φ smooth zero flat
    (chart.mono fun _ hx => hx.1) true).mp strong
  obtain ⟨T,identity⟩ := normalizeHessian (p058_l58 φ 0) positive
  obtain ⟨R,third,expand⟩ := p061_l61 φ smooth zero flat
  have order := vanishingThirdOrder_comp third T.contDiff (map_zero T)
  -- Split off the translation from the orthogonal graph coordinates.
  let A : H × ℝ →ₗ[ℝ] E := H.subtype.coprod (LinearMap.toSpanSingleton ℝ E n)
  have changeOrigin : Function.Bijective A := by
    have eq : (A : H × ℝ → E) = (fun x => -p + x) ∘ normalCoordinates p n H := by
      ext z
      change (z.1 : E) + z.2 • n = -p + (p + (z.1 : E) + z.2 • n)
      abel
    rw [eq]
    exact (Equiv.addLeft (-p)).bijective.comp bij
  let frame := (LinearEquiv.ofBijective A changeOrigin).toContinuousLinearEquiv
  let rescale := T.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let L := rescale.trans frame
  have coordinates (z : H × ℝ) : p + L z = normalCoordinates p n H (rescale z) := by
    change p + ((T z.1 : E) + z.2 • n) = p + (T z.1 : E) + z.2 • n
    exact (add_assoc _ _ _).symm
  have origin : Tendsto rescale (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using rescale.continuous.tendsto 0
  have translated : Tendsto (fun z => p + L z) (𝓝 0) (𝓝 p) := by
    have cont : Continuous (fun z => p + L z) := continuous_const.add L.continuous
    simpa only [map_zero,add_zero] using cont.tendsto 0
  refine ⟨H,L,R ∘ T,order,?_⟩
  filter_upwards [origin.eventually chart,translated.eventually h.2] with z hx hu
  rw [hu.1,coordinates,hx.1,hx.2]
  change (z.2 = φ (T z.1) ↔ _) ∧ (φ (T z.1) < z.2 ↔ _)
  rw [expand,identity]
  exact ⟨Iff.rfl,Iff.rfl⟩

abbrev StronglyConvexGraph := @exercise_2_2_11

end AffineGraph

-- At a two-sided convex point either sign is a convex defining function.
omit [CompleteSpace E] in
private lemma twoSidedDiagonal (c : curvature false r p) (d : curvature false (-r) p)
    (v : E) (hv : v ∈ definition_2_2_3 r p) : p058_l58 r p v v = 0 := by
  by_cases h : v = 0
  · simp [h]
  have ht : v ∈ definition_2_2_3 (-r) p := by
    change fderiv ℝ (-r) p v = 0
    rw [fderiv_neg,neg_apply,show fderiv ℝ r p v = 0 from hv,neg_zero]
  have neg : 0 ≤ p058_l58 (-r) p v v := d v ht h
  have e : fderiv ℝ (-r) = -fderiv ℝ r := funext fun _ => fderiv_neg
  simp only [p058_l58,e,fderiv_neg,neg_apply,neg_nonneg] at neg
  exact le_antisymm neg (c v hv h)

-- Vanishing of all directional second derivatives forces the Hessian to
-- vanish by polarization. Apply the constant-function theorem twice on a ball.
private lemma flatOnBall {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → ℝ) (sm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x)
    (z : φ 0 = 0) (flat : fderiv ℝ φ 0 = 0)
    (diag : ∀ᶠ x in 𝓝 0, ∀ v, p058_l58 φ x v v = 0) :
    ∀ᶠ x in 𝓝 0, φ x = 0 := by
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (sm.and diag)
  have h := Metric.mem_ball_self (x := (0:X)) pos
  have van (x : X) (hx : x ∈ Metric.ball 0 ε) : fderiv ℝ φ x = 0 := by
    refine Eq.trans (isOpen_ball.is_const_of_fderiv_eq_zero
      (𝕜 := ℝ) (f := fderiv ℝ φ)
      (convex_ball _ _).isPreconnected ?_ ?_ hx h) flat
    · intro y hy
      have d : ContDiffAt ℝ 1 (fderiv ℝ φ) y :=
        (sub hy).1.fderiv_right (WithTop.coe_le_coe.mpr le_top)
      exact (d.differentiableAt (by simp)).differentiableWithinAt
    · intro y hy
      ext v w
      have s : ContDiffAt ℝ 2 φ y := (sub hy).1.of_le (WithTop.coe_le_coe.mpr le_top)
      have symm : p058_l58 φ y w v = p058_l58 φ y v w := s.isSymmSndFDerivAt (by simp) w v
      have eq := (sub hy).2 (v+w)
      simp only [map_add,add_apply,(sub hy).2 v,(sub hy).2 w,symm] at eq
      change p058_l58 φ y v w = 0
      linarith
  filter_upwards [Metric.ball_mem_nhds (0:X) pos] with x hx
  exact (isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun y hy => ((sub hy).1.differentiableAt (by simp)).differentiableWithinAt)
    van hx h).trans z

-- Exercise 2.2.10, p. 62. At each point take any local defining function
-- whose two signs pass the weak convexity test. The function may vary
-- with the point. Every sufficiently small graph is its tangent plane.
theorem exercise_2_2_10
    (both : ∀ q ∈ M, ∃ s, p054_l20 ∞ M q s ∧ curvature false s q ∧ curvature false (-s) q)
    (hp : p ∈ M) :
    ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ M ↔ L (x-p) = 0 := by
  obtain ⟨r,h,_,_⟩ := both p hp
  obtain ⟨n,φ,_,_,bij,neg,sm,z,flat,chart⟩ := proposition_2_2_9 h
  let H := definition_2_2_3 r p
  let ι := H.subtypeL
  let F (x : H) := p + ι x + φ x • n
  have graph : ∀ᶠ x in 𝓝 0, F x ∈ M := by
    have lim : Tendsto (fun x : H => (x,φ x)) (𝓝 0) (𝓝 (0,0)) := by
      simpa only [z,id_eq,H] using tendsto_id.prodMk_nhds sm.self_of_nhds.continuousAt.tendsto
    exact (lim.eventually chart).mono fun _ e => e.1.mpr rfl
  have diag : ∀ᶠ a in 𝓝 0, ∀ v, p058_l58 φ a v v = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr sm,eventually_eventually_nhds.mpr graph]
      with a sa ga
    obtain ⟨s,k,c,d⟩ := both (F a) ga.self_of_nhds
    obtain ⟨t,b⟩ := graphHessianAt p n ι φ a sa ga k
    have nz : fderiv ℝ s (F a) n ≠ 0 := by
      intro e
      apply (local_data k).2.1
      ext v
      obtain ⟨⟨u,y⟩,eu⟩ := bij.2 (p+v)
      change p + ι u + y • n = p + v at eu
      rw [add_assoc] at eu
      have tu : fderiv ℝ s (F a) (ι u + (fderiv ℝ φ a u) • n) = 0 := t u
      simp [e] at tu
      rw [← add_left_cancel eu]
      simp [tu,e]
    intro v
    have hv := twoSidedDiagonal c d _ (t v)
    rw [b v v] at hv
    exact (mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr nz)
  have van := flatOnBall φ sm z flat diag
  let L := fderiv ℝ r p
  let y (x : E) := L (x-p) / L n
  let u (x : E) : H := ⟨x-p-y x • n,by
    change L _ = 0
    rw [map_sub,map_smul,smul_eq_mul,show y x * L n = _ from div_mul_cancel₀ (L (x-p)) neg.ne,sub_self]⟩
  have cy : Continuous y := by unfold y; fun_prop
  have cu : Continuous u := (show Continuous (fun x => x-p-y x • n) by fun_prop).subtype_mk _
  have lim : Tendsto (fun x => (u x,y x)) (𝓝 p) (𝓝 (0,0)) := by
    have up : u p = 0 := Subtype.ext (by simp [u,y])
    simpa only [up,show y p = 0 by simp [y]] using (cu.prodMk cy).tendsto p
  refine ⟨L,(local_data h).2.1,?_⟩
  filter_upwards [lim.eventually chart,(continuous_fst.continuousAt.tendsto.comp lim).eventually van]
    with x hx ex
  have e : normalCoordinates p n H (u x,y x) = x := by
    change p + (x-p-y x • n) + y x • n = x
    abel
  change φ (u x) = 0 at ex
  have hx' : normalCoordinates p n H (u x,y x) ∈ M ↔ y x = φ (u x) := hx.1
  rw [e,ex] at hx'
  have ln : L n ≠ 0 := neg.ne
  simpa [y,div_eq_zero_iff,ln] using hx'
abbrev TwoSidedFlatness := @exercise_2_2_10

-- In the formulation with two domains their convexity witnesses can
-- use unrelated defining functions. Exercise 2.2.4 transfers each test
-- to the corresponding orientation of the same local equation.
theorem flatFromConvexSides
    (both : ∀ q ∈ M, ∃ s U V, p054_l20 ∞ M q s ∧
      oriented ∞ U q s ∧ oriented ∞ V q (-s) ∧
      definition_2_2_7 false U q ∧ definition_2_2_7 false V q)
    (hp : p ∈ M) :
    ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ M ↔ L (x-p) = 0 := by
  refine exercise_2_2_10 (fun q hq => ?_) hp
  obtain ⟨s,U,V,h,u,v,⟨_,_,a,c⟩,_,_,b,d⟩ := both q hq
  exact ⟨s,h,(exercise_2_2_4 a u false).mp c,(exercise_2_2_4 b v false).mp d⟩

section BoundaryConvexity
variable {U : Set E}

-- A nonnegative Hessian in a whole ball keeps the graph above
-- its tangent plane. Apply the mean value theorem twice on a radius.
private lemma graphAboveTangent {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → ℝ) (smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x)
    (zero : φ 0 = 0) (flat : fderiv ℝ φ 0 = 0)
    (diag : ∀ᶠ x in 𝓝 0, ∀ v, 0 ≤ p058_l58 φ x v v) :
    ∀ᶠ x in 𝓝 0, 0 ≤ φ x := by
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (smooth.and diag)
  filter_upwards [ball_mem_nhds (0 : X) pos] with v hv
  let L (t : ℝ) := t • v
  let slope (t : ℝ) := fderiv ℝ φ (L t) v
  have small (t) (ht : t ∈ Icc (0 : ℝ) 1) : L t ∈ ball (0 : X) ε := by
    simpa [L,AffineMap.coe_lineMap] using (convex_ball (0 : X) ε).segment_subset (mem_ball_self pos) hv
      (lineMap_mem_segment ℝ 0 v ht)
  have velocity (t) : HasDerivAt L v t := by simpa [L] using (hasDerivAt_id' t).smul_const v
  have first (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (φ ∘ L) (slope t) t :=
    ((sub (small t ht)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (velocity t)
  have second (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt slope (p058_l58 φ (L t) v v) t := by
    have grad : ContDiffAt ℝ 1 (fderiv ℝ φ) (L t) :=
      (sub (small t ht)).1.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have along := grad.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (velocity t)
    simpa [slope,Function.comp_def,p058_l58] using along.clm_apply (hasDerivAt_const t v)
  obtain ⟨t,ht,step⟩ := exists_hasDerivAt_eq_slope (φ ∘ L) slope zero_lt_one
    (fun y hy => (first y hy).continuousAt.continuousWithinAt)
    (fun y hy => first y (Ioo_subset_Icc_self hy))
  have restrict := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2.le
  obtain ⟨u,hu,next⟩ := exists_hasDerivAt_eq_slope slope (fun y => p058_l58 φ (L y) v v) ht.1
    (fun y hy => (second y (restrict hy)).continuousAt.continuousWithinAt)
    (fun y hy => second y (restrict (Ioo_subset_Icc_self hy)))
  have increase := (sub (small u (restrict (Ioo_subset_Icc_self hu)))).2 v
  rw [next,le_div_iff₀ (sub_pos.mpr ht.1),zero_mul,step] at increase
  simpa [L,slope,flat,zero] using increase

-- At each boundary point take one defining function for a whole
-- neighborhood. The nearby convexity tests can use other equations.
private lemma localSupport (domain : p058_l55 false U) (hp : p ∈ frontier U) :
    ∃ L : E →L[ℝ] ℝ, ∀ᶠ x in 𝓝 p,
      (x ∈ U → L x < L p) ∧ (x ∈ closure U → L x ≤ L p) := by
  obtain ⟨_,r,h,_⟩ := domain.2.2.2 p hp
  obtain ⟨n,φ,_,_,_,neg,sm,z,flat,chart⟩ := proposition_2_2_9 h.1
  let H := definition_2_2_3 r p
  let ι := H.subtypeL
  let F (x : H) := p + ι x + φ x • n
  have graph : ∀ᶠ x in 𝓝 0, F x ∈ frontier U := by
    have lim : Tendsto (fun x : H => (x,φ x)) (𝓝 0) (𝓝 (0,0)) := by
      simpa only [z,id_eq,H] using tendsto_id.prodMk_nhds sm.self_of_nhds.continuousAt.tendsto
    exact (lim.eventually chart).mono fun _ e => e.1.mpr rfl
  have approach : Tendsto F (𝓝 0) (𝓝 p) := by
    have c : ContinuousAt F 0 :=
      (continuousAt_const.add ι.continuous.continuousAt).add
        (sm.self_of_nhds.continuousAt.smul continuousAt_const)
    simpa [F,z] using c.tendsto
  have keep : ∀ᶠ x in 𝓝 p, x ∈ frontier U → oriented ∞ U x r := by
    obtain ⟨⟨_,V,hV,o,d,t⟩,sg⟩ := h
    filter_upwards [hV,eventually_eventually_nhds.mpr sg] with x xv xs
    exact fun hx => ⟨⟨hx,V,o.mem_nhds xv,o,d,t⟩,xs⟩
  have slope : ∀ᶠ x in 𝓝 p, fderiv ℝ r x n < 0 := by
    have d : ContDiffAt ℝ 1 (fderiv ℝ r) p :=
      (local_data h.1).1.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    exact (d.continuousAt.clm_apply continuousAt_const).eventually (gt_mem_nhds neg)
  have diag : ∀ᶠ a in 𝓝 0, ∀ v, 0 ≤ p058_l58 φ a v v := by
    filter_upwards [eventually_eventually_nhds.mpr sm,eventually_eventually_nhds.mpr graph,
      approach.eventually keep,approach.eventually slope] with a sa ga ha na
    have boundary := ga.self_of_nhds
    obtain ⟨_,s,k,c⟩ := domain.2.2.2 _ boundary
    obtain ⟨t,b⟩ := graphHessianAt p n ι φ a sa ga (ha boundary).1
    have testAll (w : E) (hw : w ∈ definition_2_2_3 r (F a)) :
        0 ≤ p058_l58 r (F a) w w := by
      by_cases zero : w = 0
      · simp [zero]
      exact (exercise_2_2_4 k (ha boundary) false).mp c w hw zero
    intro v
    have positive := testAll _ (t v)
    rw [b v v] at positive
    exact nonneg_of_mul_nonneg_right positive (neg_pos.mpr na)
  have above := graphAboveTangent φ sm z flat diag
  let L := fderiv ℝ r p
  let y (x : E) := L (x-p) / L n
  let u (x : E) : H := ⟨x-p-y x • n,by
    change L _ = 0
    rw [map_sub,map_smul,smul_eq_mul,show y x * L n = _ from div_mul_cancel₀ (L (x-p)) neg.ne,sub_self]⟩
  have cy : Continuous y := by unfold y; fun_prop
  have cu : Continuous u := (show Continuous (fun x => x-p-y x • n) by fun_prop).subtype_mk _
  have up : u p = 0 := Subtype.ext (by simp [u,y])
  have lim : Tendsto (fun x => (u x,y x)) (𝓝 p) (𝓝 (0,0)) := by
    simpa only [up,show y p = 0 by simp [y]] using (cu.prodMk cy).tendsto p
  refine ⟨L,?_⟩
  filter_upwards [lim.eventually chart,(continuous_fst.continuousAt.tendsto.comp lim).eventually above,
    h.2] with x hx bound sign
  have e : normalCoordinates p n H (u x,y x) = x := by
    change p + (x-p-y x • n) + y x • n = x
    abel
  change 0 ≤ φ (u x) at bound
  change (normalCoordinates p n H (u x,y x) ∈ frontier U ↔ y x = φ (u x)) ∧
    (r (normalCoordinates p n H (u x,y x)) < 0 ↔ φ (u x) < y x) at hx
  rw [e] at hx
  have height : L x - L p = y x * L n := by rw [← map_sub]; exact (div_mul_cancel₀ _ neg.ne).symm
  have inside (mem : x ∈ U) : L x < L p := by
    rw [← sub_neg,height]
    exact mul_neg_of_pos_of_neg (bound.trans_lt (hx.2.mp (sign.1.mp mem))) neg
  refine ⟨inside,fun closed => ?_⟩
  by_cases mem : x ∈ U
  · exact (inside mem).le
  have boundary : x ∈ frontier U := ⟨closed,fun hi => mem (interior_subset hi)⟩
  rw [← sub_nonpos,height,hx.1.mp boundary]
  exact mul_nonpos_of_nonneg_of_nonpos bound neg.le

-- A segment in the closure, with both endpoints inside, cannot
-- first touch the frontier. At a contact time the supporting
-- functional has a local maximum on a line, hence zero slope.
private lemma noBoundaryContact (domain : p058_l55 false U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (closed : segment ℝ x y ⊆ closure U) :
    segment ℝ x y ⊆ U := by
  let F : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have velocity (t : ℝ) : HasDerivAt F (y-x) t := by
    simpa [F,AffineMap.coe_lineMap] using ((hasDerivAt_id' t).smul_const (y-x)).add_const x
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (velocity t).continuousAt
  rw [segment_eq_image_lineMap,image_subset_iff]
  change Icc (0 : ℝ) 1 ⊆ F ⁻¹' U
  apply isPreconnected_Icc.subset_of_closure_inter_subset (domain.1.1.preimage cont)
    ⟨0,left_mem_Icc.mpr zero_le_one,by simpa [F] using hx⟩
  rintro t ⟨limit,time⟩
  change F t ∈ U
  by_contra outside
  have interiorTime : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne time.1 ?_,lt_of_le_of_ne time.2 ?_⟩
    · rintro rfl
      exact outside (by simpa [F] using hx)
    · rintro rfl
      exact outside (by simpa [F] using hy)
  have inClosure (a) (ha : a ∈ Icc (0 : ℝ) 1) : F a ∈ closure U :=
    closed (lineMap_mem_segment ℝ x y ha)
  have edge : F t ∈ frontier U := ⟨inClosure t time,fun hi => outside (interior_subset hi)⟩
  obtain ⟨L,support⟩ := localSupport domain edge
  have nearby := (velocity t).continuousAt.eventually support
  have peak : IsLocalMax (L ∘ F) t := by
    filter_upwards [nearby,isOpen_Ioo.mem_nhds interiorTime] with a ha ia
    exact ha.2 (inClosure a (Ioo_subset_Icc_self ia))
  have zero := peak.hasDerivAt_eq_zero (L.hasFDerivAt.comp_hasDerivAt t (velocity t))
  obtain ⟨a,inside,strict⟩ := ((mem_closure_iff_frequently.mp limit).and_eventually nearby).exists
  apply (strict.1 inside).ne
  simp [F,AffineMap.coe_lineMap,zero]

-- Lebl states the converse to Exercise 2.2.12 without a proof.
-- Fix x and vary the endpoint y. Compactness of the parameter interval
-- makes visibility open. The preceding lemma makes it closed in U.
theorem p062_l16 (domain : p058_l55 false U) : p048_l25 U := by
  rw [p048_l25,convex_iff_segment_subset]
  intro x hx
  let V := {y | segment ℝ x y ⊆ U}
  let F (q : E × ℝ) := (1 - q.2) • x + q.2 • q.1
  have cont : Continuous F := by unfold F; fun_prop
  have openV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have e : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, F (z,t) ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      apply cont.continuousAt.eventually
      apply domain.1.1.mem_nhds
      apply hy
      rw [segment_eq_image]
      exact ⟨t,ht,rfl⟩
    filter_upwards [e] with z hz
    change segment ℝ x z ⊆ U
    rw [segment_eq_image]
    exact image_subset_iff.mpr fun t ht => hz t ht
  have visible : U ⊆ V := by
    have vx : x ∈ V := by simpa [V] using hx
    apply domain.1.2.isPreconnected.subset_of_closure_inter_subset openV ⟨x,hx,vx⟩
    rintro y ⟨limit,hy⟩
    apply noBoundaryContact domain hx hy
    rw [segment_eq_image]
    rintro _ ⟨t,ht,rfl⟩
    have c : Continuous (fun z => F (z,t)) := cont.comp (continuous_id.prodMk continuous_const)
    have maps : MapsTo (fun z => F (z,t)) V U := by
      intro z hz
      apply hz
      rw [segment_eq_image]
      exact ⟨t,ht,rfl⟩
    exact maps.closure c limit
  exact fun _ hy => visible hy

abbrev BoundaryConvexityImpliesGeometricConvexity := @p062_l16

end BoundaryConvexity

section UnitaryGraph

open Complex Chapter01
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  {n : ℕ}

-- The product coordinates carry the sup norm in Lean. Specify that
-- the complex linear frame preserves the Euclidean squared norm.
lemma inwardUnitaryFrame (dim : Module.finrank ℂ X = n + 1) (N : X) (unit : ‖N‖ = 1) :
    ∃ F : (Space n × ℂ) ≃L[ℂ] X,
      (∀ z, ‖F z‖^2 = ‖euclid n z.1‖^2 + ‖z.2‖^2) ∧
      F (0,I) = N ∧ ∀ z, (inner ℂ N (F z)).re = z.2.im := by
  letI : Fact (Module.finrank ℂ X = n + 1) := ⟨dim⟩
  have nz : N ≠ 0 := by intro h; simp [h] at unit
  let H := (Submodule.span ℂ {N})ᗮ
  let basis : OrthonormalBasis (Fin n) ℂ H := OrthonormalBasis.fromOrthogonalSpanSingleton n nz
  let V : Space n ≃L[ℂ] H := (euclid n).trans basis.repr.symm.toContinuousLinearEquiv
  let horizontal := H.subtype.comp V.toLinearEquiv.toLinearMap
  let F : Space n × ℂ →ₗ[ℂ] X := horizontal.comp (LinearMap.fst ℂ (Space n) ℂ) +
    (LinearMap.snd ℂ (Space n) ℂ).smulRight ((-I) • N)
  have sum (z) : F z = (V z.1 : X) + z.2 • (-I) • N := rfl
  have orth (x : Space n) : inner ℂ N (V x : X) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (V x).property
  have lengths (z) : ‖F z‖^2 = ‖euclid n z.1‖^2 + ‖z.2‖^2 := by
    have zero : inner ℂ (V z.1 : X) (z.2 • (-I) • N) = 0 := by
      rw [inner_smul_right,inner_smul_right,inner_eq_zero_symm.mp (orth z.1),mul_zero,mul_zero]
    have length : ‖(V z.1 : X)‖ = ‖euclid n z.1‖ := basis.repr.symm.norm_map _
    rw [sum,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ zero,length]
    simp [norm_smul,unit,sq]
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro z eq
    have h := lengths z
    rw [eq,norm_zero] at h
    have x : ‖euclid n z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.2‖]
    have y : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖euclid n z.1‖]
    exact Prod.ext ((euclid n).map_eq_zero_iff.mp (norm_eq_zero.mp x)) (norm_eq_zero.mp y)
  have dimension : Module.finrank ℂ (Space n × ℂ) = Module.finrank ℂ X := by
    rw [dim,Module.finrank_prod,Module.finrank_self,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp inj
  refine ⟨(LinearEquiv.ofBijective F ⟨inj,surj⟩).toContinuousLinearEquiv,lengths,?_,?_⟩
  · change F (0,I) = N
    simp [sum,smul_smul]
  · intro z
    change (inner ℂ N (F z)).re = _
    simp [sum,inner_add_right,orth,inner_smul_right,inner_self_eq_norm_sq_to_K,unit]

-- Apply the real graph theorem, then rotate only inside the
-- horizontal hyperplane. The last imaginary direction is N.
lemma hypersurfaceUnitaryGraph {M : Set X} {p : X} {r : X → ℝ}
    (dim : Module.finrank ℂ X = n + 1) (regular : p054_l20 ∞ M p r) :
    ∃ (F : (Space n × ℂ) ≃L[ℂ] X) (φ : Space n × ℝ → ℝ) (k : ℝ),
      (∀ z, ‖F z‖^2 = ‖euclid n z.1‖^2 + ‖z.2‖^2) ∧ k < 0 ∧
      (∀ z, fderiv ℝ r p (F z) = z.2.im * k) ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ φ z) ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, (p + F z ∈ M ↔ z.2.im = φ (z.1,z.2.re)) ∧
        (r (p + F z) < 0 ↔ φ (z.1,z.2.re) < z.2.im) := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.complexToReal
  let H := definition_2_2_3 r p
  obtain ⟨N,g,unit,orth,bij,neg,near,zero,flat,graph⟩ := proposition_2_2_9 regular
  obtain ⟨F,lengths,vertical,height⟩ := inwardUnitaryFrame dim N unit
  have slope (z) : fderiv ℝ r p (F z) = z.2.im * fderiv ℝ r p N := by
    obtain ⟨w,eq⟩ := bij.2 (p + F z)
    have split : (w.1 : X) + w.2 • N = F z := by
      unfold normalCoordinates at eq
      rw [add_assoc] at eq
      exact add_left_cancel eq
    have h : inner ℝ N (F z) = z.2.im := height z
    rw [← split,inner_add_right,orth _ w.1.property,inner_smul_right,
      real_inner_self_eq_norm_sq,unit] at h
    have k : w.2 = z.2.im := by simpa using h
    have tangent : fderiv ℝ r p w.1 = 0 := w.1.property
    rw [← split,map_add,tangent,zero_add,map_smul,k,smul_eq_mul]
  let axes : (Space n × ℝ) →L[ℝ] (Space n × ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (ofRealCLM.comp (ContinuousLinearMap.snd ℝ _ _))
  let L := (F.toContinuousLinearMap.restrictScalars ℝ).comp axes
  have horizontal (z) : L z ∈ H := by
    change fderiv ℝ r p (F (z.1,z.2)) = 0
    simp [slope]
  let A := L.codRestrict H horizontal
  let φ := g ∘ A
  have regularAt : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
  refine ⟨F,φ,_,lengths,neg,slope,?_,?_,?_,?_⟩
  · filter_upwards [regularAt.eventually near] with z hz
    exact hz.comp z A.contDiff.contDiffAt
  · simp [φ,zero]
  · have smooth := near.self_of_nhds
    have dg : HasFDerivAt g (0 : H →L[ℝ] ℝ) (A 0) := by
      rw [map_zero,← flat]
      exact (smooth.differentiableAt (by simp)).hasFDerivAt
    exact (dg.comp 0 A.hasFDerivAt).fderiv.trans (by simp)
  · let split (z : Space n × ℂ) := (A (z.1,z.2.re),z.2.im)
    have tend : Tendsto split (𝓝 0) (𝓝 (0,0)) := by
      have cont : Continuous split := by unfold split; fun_prop
      simpa [split,Prod.mk_zero_zero] using cont.tendsto 0
    filter_upwards [tend.eventually graph] with z hz
    have frame : normalCoordinates p N H (split z) = p + F z := by
      change p + F (z.1,z.2.re) + z.2.im • N = _
      rw [add_assoc,← vertical,← Complex.coe_smul,← map_smul,← map_add]
      congr 2
      apply Prod.ext <;> simp [Complex.re_add_im]
    rw [frame] at hz
    exact hz

-- In each type record the subspace of direction parameters. For the
-- conjugate type this is a conjugate-linear parametrization. The real
-- residual direction and its formal imaginary multiple give one line.
omit [FiniteDimensional ℂ X] in
private lemma unitaryTangentSpaces {p : X} {r : X → ℝ}
    (F : (Space n × ℂ) ≃L[ℂ] X) {k : ℝ} (neg : k < 0)
    (slope : ∀ z, fderiv ℝ r p (F z) = z.2.im * k) :
    let L := F.toLinearEquiv.toLinearMap
    let H := LinearMap.range (L.comp (LinearMap.inl ℂ (Space n) ℂ))
    let B := LinearMap.range (L.comp (LinearMap.inr ℂ (Space n) ℂ))
    (∀ anti v, p063_l03 anti v ∈ p064_l56 r p ↔ v ∈ H) ∧
    Module.finrank ℂ H = n ∧ Module.finrank ℂ B = 1 ∧
    ∀ z : X × X, z ∈ p064_l56 r p ∧ z.1 ∈ B ∧ z.2 ∈ B ↔
      ∃ t : ℂ, z = (t.re • F (0,1), t.im • F (0,1)) := by
  intro L H B
  have tangent (z : Space n × ℂ) : fderiv ℝ r p (F z) = 0 ↔ z.2.im = 0 := by
    rw [slope,mul_eq_zero]
    simp [neg.ne]
  have horizontal (z : Space n × ℂ) : F z ∈ H ↔ z.2 = 0 := by
    constructor
    · rintro ⟨w,hw⟩
      have eq : (w,(0:ℂ)) = z := F.injective hw
      exact (congrArg Prod.snd eq).symm
    · intro hz
      exact ⟨z.1,congrArg F (Prod.ext rfl hz.symm)⟩
  have vertical (x : X) : fderiv ℝ r p x = 0 ∧ x ∈ B ↔ ∃ a : ℝ, x = a • F (0,1) := by
    constructor
    · rintro ⟨hx,w,rfl⟩
      change fderiv ℝ r p (F (0,w)) = 0 at hx
      have real : w.im = 0 := (tangent _).mp hx
      refine ⟨w.re,?_⟩
      change F (0,w) = _
      rw [← Complex.coe_smul,← map_smul]
      apply congrArg F
      exact Prod.ext (by simp) (by simp [Complex.ext_iff,real])
    · rintro ⟨a,rfl⟩
      rw [← Complex.coe_smul,← map_smul]
      exact ⟨(tangent _).mpr (by simp),⟨a,congrArg F (Prod.ext (by simp) (by simp))⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro anti v
    obtain ⟨z,rfl⟩ := F.surjective v
    rw [horizontal]
    have rotated : fderiv ℝ r p (I • F z) = 0 ↔ z.2.re = 0 := by
      rw [← map_smul,tangent]
      simp
    cases anti <;> simp [p063_l03,p064_l56,tangent,rotated,Complex.ext_iff,and_comm]
  · have inj : Function.Injective (L.comp (LinearMap.inl ℂ (Space n) ℂ)) :=
      fun _ _ h => congrArg Prod.fst (F.injective h)
    unfold H
    rw [LinearMap.finrank_range_of_inj inj,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  · have inj : Function.Injective (L.comp (LinearMap.inr ℂ (Space n) ℂ)) :=
      fun _ _ h => congrArg Prod.snd (F.injective h)
    exact (LinearMap.finrank_range_of_inj inj).trans (Module.finrank_self ℂ)
  · intro z
    constructor
    · rintro ⟨⟨dz,dw⟩,hz,hw⟩
      obtain ⟨a,ha⟩ := (vertical _).mp ⟨dz,hz⟩
      obtain ⟨b,hb⟩ := (vertical _).mp ⟨dw,hw⟩
      exact ⟨⟨a,b⟩,Prod.ext ha hb⟩
    · rintro ⟨t,rfl⟩
      have left := (vertical _).mpr ⟨t.re,rfl⟩
      have right := (vertical _).mpr ⟨t.im,rfl⟩
      exact ⟨⟨left.1,right.1⟩,left.2,right.2⟩

theorem proposition_2_3_3 {M : Set X} {p : X} {r : X → ℝ}
    (dim : Module.finrank ℂ X = n + 1) (regular : p054_l20 ∞ M p r) :
    ∃ (F : (Space n × ℂ) ≃L[ℂ] X) (φ : Space n × ℝ → ℝ),
      let L := F.toLinearEquiv.toLinearMap
      let H := LinearMap.range (L.comp (LinearMap.inl ℂ (Space n) ℂ))
      let B := LinearMap.range (L.comp (LinearMap.inr ℂ (Space n) ℂ))
      (∀ z, ‖F z‖^2 = ‖euclid n z.1‖^2 + ‖z.2‖^2) ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ φ z) ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, p + F z ∈ M ↔ z.2.im = φ (z.1,z.2.re)) ∧
      (∀ D, oriented ∞ D p r → ∀ᶠ z in 𝓝 0, p + F z ∈ D ↔ φ (z.1,z.2.re) < z.2.im) ∧
      (∀ anti v, p063_l03 anti v ∈ p064_l56 r p ↔ v ∈ H) ∧
      Module.finrank ℂ H = n ∧ Module.finrank ℂ B = 1 ∧
      ∀ z : X × X, z ∈ p064_l56 r p ∧ z.1 ∈ B ∧ z.2 ∈ B ↔
        ∃ t : ℂ, z = (t.re • F (0,1), t.im • F (0,1)) := by
  obtain ⟨F,φ,k,isometry,neg,slope,smooth,zero,flat,graph⟩ := hypersurfaceUnitaryGraph dim regular
  refine ⟨F,φ,isometry,smooth,zero,flat,graph.mono (fun _ h => h.1),?_,
    unitaryTangentSpaces F neg slope⟩
  intro D sign
  have translate : Tendsto (fun z => p + F z) (𝓝 0) (𝓝 p) := by
    have cont : Continuous (fun z => p + F z) := continuous_const.add F.continuous
    simpa only [map_zero,add_zero] using cont.tendsto 0
  filter_upwards [translate.eventually sign.2,graph] with z side hz
  exact side.1.trans hz.2

abbrev UnitaryHypersurfaceGraph := @proposition_2_3_3

end UnitaryGraph

section LastCoordinate
open Chapter01 Complex
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

-- Re-solve the graph after a coordinate change whose linear part
-- preserves the horizontal hyperplane. Keep the exact interior side.
private lemma solveHeight [CompleteSpace X] {s : X × ℂ → ℝ}
    (near : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ s x) (zero : s 0 = 0)
    (slope : ∀ x, fderiv ℝ s 0 x = -x.2.im) :
    ∃ R : X × ℝ → ℝ, p060_l26 3 R 0 ∧ ∀ᶠ z in 𝓝 (0 : X × ℂ),
      let v := (z.1, (z.2.re : ℂ))
      let height := p058_l58 s 0 v v / 2 + R (z.1,z.2.re)
      (s z = 0 ↔ z.2.im = height) ∧ (s z < 0 ↔ height < z.2.im) := by
  let n : X × ℂ := (0,I)
  let N := {z | s z = 0}
  have unit : ‖n‖ = 1 := by simp [n,Prod.norm_def]
  have dn : fderiv ℝ s 0 n = -1 := by simp [slope,n]
  have level : p054_l20 ∞ N 0 s := by
    have d : ContDiffAt ℝ 1 (fderiv ℝ s) 0 :=
      near.self_of_nhds.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have nonzero : fderiv ℝ s 0 ≠ 0 := by intro h; simp [h] at dn
    obtain ⟨V,sub,op,hV⟩ := _root_.mem_nhds_iff.mp (near.and (d.continuousAt.eventually_ne nonzero))
    exact ⟨zero,V,op.mem_nhds hV,op,fun x hx => (sub hx).1.contDiffWithinAt,
      fun x hx => ⟨(sub hx).2,Iff.rfl⟩⟩
  let A : (X × ℝ) →L[ℝ] (X × ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (ofRealCLM.comp (ContinuousLinearMap.snd ℝ _ _))
  have horizontal (x) : fderiv ℝ s 0 (A x) = 0 := by
    rw [slope]
    exact neg_zero
  obtain ⟨φ,smooth,base,flat,chart⟩ := graphAlong level unit (by rw [dn]; norm_num) A horizontal
  have graph : ∀ᶠ x in 𝓝 0, 0 + A x + φ x • n ∈ N := by
    have lim : Tendsto (fun x => (x,φ x)) (𝓝 0) (𝓝 (0,0)) := by
      simpa only [base,id_eq] using tendsto_id.prodMk_nhds smooth.self_of_nhds.continuousAt.tendsto
    exact (lim.eventually chart).mono fun _ h => h.1.mpr rfl
  have hessian (x) : p058_l58 φ 0 x x = p058_l58 s 0 (A x) (A x) := by
    have h : p054_l20 ∞ N (0 + A 0 + φ 0 • n) s := by simpa [base] using level
    have eq := (graphHessianAt 0 n A φ 0 smooth graph h).2 x x
    simpa [flat,base,dn] using eq.symm
  obtain ⟨R,order,expansion⟩ := p061_l61 φ smooth base flat
  refine ⟨R,order,?_⟩
  let split (z : X × ℂ) := ((z.1,z.2.re),z.2.im)
  have tend : Tendsto split (𝓝 0) (𝓝 (0,0)) := by
    have cont : Continuous split := by unfold split; fun_prop
    simpa [split,Prod.mk_zero_zero] using cont.tendsto 0
  filter_upwards [tend.eventually chart] with z hz
  have recover : 0 + A (split z).1 + (split z).2 • n = z := by
    change 0 + (z.1,(z.2.re : ℂ)) + z.2.im • ((0,I) : X × ℂ) = z
    apply Prod.ext <;> simp [← Complex.coe_smul,Complex.re_add_im]
  rw [recover,expansion,hessian] at hz
  exact hz

-- In the book's coordinates the correction is i a w² + 2i w Lz.
-- Working directly with the row L also covers the case L = 0.
def lastCoordinateChange (a : ℝ) (L : X →L[ℂ] ℂ) (z : X × ℂ) :=
  (z.1,z.2 + I * z.2 * (a * z.2 + 2 * L z.1))

private lemma lastCoordinateJets (a : ℝ) (L : X →L[ℂ] ℂ) :
    let F := lastCoordinateChange a L
    fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (X × ℂ) ∧
    ∀ v, (fderiv ℂ (fderiv ℂ F) 0 v v).2 = 2 * (I * v.2 * (a * v.2 + 2 * L v.1)) := by
  let W := ContinuousLinearMap.snd ℂ X ℂ
  let Z := ContinuousLinearMap.fst ℂ X ℂ
  let row := (a : ℂ) • W + (2 : ℂ) • L.comp Z
  let C := ((ContinuousLinearMap.smulRightL ℂ (X × ℂ) ℂ) (I • W)).comp row
  let B := (2 : ℂ)⁻¹ • (C + C.flip)
  have symmetric (v w) : B v w = B w v := by simp [B,add_comm]
  have value (v) : B v v = I * v.2 * (a * v.2 + 2 * L v.1) := by
    change (2 : ℂ)⁻¹ * (I * v.2 * (a * v.2 + 2 * L v.1) + I * v.2 * (a * v.2 + 2 * L v.1)) = _
    ring
  let b : X × ℂ := (0,1)
  have eq : lastCoordinateChange a L = quadraticCorrection 0 b B := by
    funext v
    apply Prod.ext <;> simp [lastCoordinateChange,quadraticCorrection,b,value]
  dsimp only
  rw [eq]
  obtain ⟨first,second⟩ := correctionDerivatives 0 b B symmetric
  refine ⟨first,fun v => ?_⟩
  rw [second,value]
  simp [b]

-- Pages 73–74. In the graph equation s(z,w) = φ(z,Re w) − Im w
-- the derivative at zero is −Im dw. The computation works for any
-- smooth equation with this first derivative.
theorem p073_l19 [FiniteDimensional ℂ X] {s : X × ℂ → ℝ}
    (near : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ s x) (zero : s 0 = 0)
    (slope : ∀ x, fderiv ℝ s 0 x = -x.2.im) :
    ∃ (a : ℝ) (L : X →L[ℂ] ℂ) (R : X × ℝ → ℝ),
      let F := lastCoordinateChange a L
      ContDiff ℂ ∞ F ∧ F 0 = 0 ∧ fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (X × ℂ) ∧
      (∃ G, (∀ᶠ x in 𝓝 0, G (F x) = x) ∧ ∀ᶠ y in 𝓝 0, F (G y) = y ∧ DifferentiableAt ℂ G y) ∧
      p060_l26 3 R 0 ∧ ∀ᶠ z in 𝓝 (0 : X × ℂ),
        let height := p058_l58 s 0 (z.1,0) (z.1,0) / 2 + R (z.1,z.2.re)
        (s (F z) = 0 ↔ z.2.im = height) ∧ (s (F z) < 0 ↔ height < z.2.im) := by
  let H := p058_l58 s 0
  let e : X × ℂ := (0,1)
  let a := H e e / 2
  let row := (H e).comp (ContinuousLinearMap.inl ℝ X ℂ)
  let L : X →L[ℂ] ℂ := (2 : ℂ)⁻¹ • StrongDual.extendRCLike row
  have mixed (z) : 2 * (L z).re = H e (z,0) := by
    have h : (StrongDual.extendRCLike row z : ℂ).re = H e (z,0) :=
      StrongDual.re_extendRCLike_apply (𝕜 := ℂ) row z
    have two : 2 * L z = StrongDual.extendRCLike row z := by
      simp only [L,smul_apply,smul_eq_mul]
      field_simp
    rw [← two] at h
    simpa using h
  let F := lastCoordinateChange a L
  have hol : ContDiff ℂ ∞ F := by unfold F lastCoordinateChange; fun_prop
  have origin : F 0 = 0 := by simp [F,lastCoordinateChange,Prod.mk_zero_zero]
  obtain ⟨first,second⟩ := lastCoordinateJets a L
  have derivative : HasFDerivAt F (ContinuousLinearMap.id ℂ (X × ℂ)) 0 := by
    rw [← first]
    exact (hol.differentiable (by simp) 0).hasFDerivAt
  have tend : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [origin] using hol.continuous.tendsto 0
  have smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (s ∘ F) x := by
    filter_upwards [tend.eventually near] with x hx
    exact hx.comp x (hol.restrict_scalars ℝ).contDiffAt
  have linear (v) : fderiv ℝ (s ∘ F) 0 v = -v.2.im := by
    have outer : DifferentiableAt ℝ s (F 0) := by
      rw [origin]
      exact near.self_of_nhds.differentiableAt (by simp)
    rw [(outer.hasFDerivAt.comp 0 (derivative.restrictScalars ℝ)).fderiv,
      ContinuousLinearMap.comp_apply,origin]
    exact slope v
  have twice : ContDiffAt ℝ 2 s 0 := near.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)
  have adjust (z : X) (t : ℝ) :
      p058_l58 (s ∘ F) 0 (z,t) (z,t) = p058_l58 s 0 (z,0) (z,0) := by
    have h := holomorphicHessianChain
      (hol.of_le (WithTop.coe_le_coe.mpr le_top : 2 ≤ (∞ : WithTop ℕ∞))).contDiffAt
      (r := s) (p := 0) (by rwa [origin]) (z,t) (z,t)
    change fderiv ℂ F 0 = _ at first
    change ∀ v, (fderiv ℂ (fderiv ℂ F) 0 v v).2 = _ at second
    rw [h,origin,slope,first,second]
    have split : (z,(t : ℂ)) = (z,0) + t • e := by
      apply Prod.ext <;> simp [e,← Complex.coe_smul]
    have symmetry : H (z,0) e = H e (z,0) := twice.isSymmSndFDerivAt (by simp) _ _
    have expand : H (z,t) (z,t) = H (z,0) (z,0) + 2*t*H e (z,0) + t^2*H e e := by
      rw [split]
      simp only [map_add,map_smul,add_apply,smul_apply,
        smul_eq_mul,symmetry]
      ring
    simp only [ContinuousLinearMap.id_apply,Complex.mul_im,Complex.mul_re,
      Complex.add_im,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
    change _ + H (z,t) (z,t) = H (z,0) (z,0)
    rw [expand,← mixed]
    unfold a
    ring
  obtain ⟨R,order,graph⟩ := solveHeight smooth (by simp [origin,zero]) linear
  refine ⟨a,L,R,hol,origin,first,?_,order,?_⟩
  · have inv := local_inverse isOpen_univ (hol.differentiable (by simp)).differentiableOn
      (mem_univ 0) derivative (fun _ _ h => h)
    rwa [origin] at inv
  · filter_upwards [graph] with z hz
    dsimp only at hz
    rw [adjust] at hz
    exact hz

abbrev RemoveRealCoordinateTerms := @p073_l19

end LastCoordinate

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
end
