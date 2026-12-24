import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Tangent
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev p058_l58 (r : E → ℝ) (p : E) := fderiv ℝ (fderiv ℝ r) p
abbrev Hessian := @p058_l58

def test (strong : Bool) (a : ℝ) : Prop := if strong then 0 < a else 0 ≤ a

def curvature (strong : Bool) (r : E → ℝ) (p : E) :=
  ∀ v ∈ definition_2_2_3 r p, v ≠ 0 → test strong (p058_l58 r p v v)

def definition_2_2_7 (strong : Bool) (U : Set E) (p : E) :=
  p054_l25 U ∧ ∃ r, oriented ∞ U p r ∧ curvature strong r p
abbrev ConvexAtBoundary := @definition_2_2_7

def p058_l55 (strong : Bool) (U : Set E) :=
  Chapter00.p006_l08 U ∧ p054_l25 U ∧ (strong = true → Bornology.IsBounded U) ∧
  ∀ p ∈ frontier U, definition_2_2_7 strong U p
abbrev BoundaryConvexDomain := @p058_l55

def p060_l26 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (p : E) :=
  ContDiffAt ℝ ∞ f p ∧ ∀ j < k, iteratedFDeriv ℝ j f p = 0
abbrev VanishingJet := @p060_l26

section Ball
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def radial (x : G) : ℝ := ‖x‖ ^ 2 - 1

lemma radial_deriv : fderiv ℝ (radial (G := G)) = fun x => (2 : ℕ) • innerSL ℝ x := by
  funext x; unfold radial; rw [fderiv_sub_const, fderiv_norm_sq_apply] <;> rfl

lemma radial_hess (p v w : G) : p058_l58 radial p v w = 2 * ⟪v,w⟫ := by
  rw [p058_l58,radial_deriv]
  change fderiv ℝ (fun x => (2 : ℕ) • innerSL ℝ x) p v w = _
  rw [fderiv_fun_const_smul (ContinuousLinearMap.differentiableAt _),ContinuousLinearMap.fderiv]
  simp [two_smul,two_mul]; rfl

theorem p055_l11 (p : G) (hp : p ∈ frontier (ball (0 : G) 1)) :
    oriented ∞ (ball 0 1) p radial := by
  have m (x : G) : x ∈ frontier (ball (0 : G) 1) ↔ radial x = 0 := by
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right,radial]
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg x]
  have ne : p ≠ 0 := by
    intro e; subst p; simp [frontier_ball _ one_ne_zero,mem_sphere] at hp
  refine ⟨⟨hp,{0}ᶜ,isClosed_singleton.isOpen_compl.mem_nhds ne,
    isClosed_singleton.isOpen_compl,((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn,
    fun x hx => ⟨?_,m x⟩⟩,Eventually.of_forall fun x => ?_⟩
  · intro e
    rw [radial_deriv] at e
    have h := congrArg (fun L : G →L[ℝ] ℝ => L x) e
    simp [two_smul,real_inner_self_eq_norm_sq] at h
    exact hx h
  · rw [closure_ball _ one_ne_zero,mem_ball,mem_closedBall,dist_zero_right,not_le,radial]
    constructor <;> constructor <;> intro h <;> nlinarith [norm_nonneg x]
abbrev BallDefiner := @p055_l11

theorem example_2_2_8 (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    p058_l55 true (ball (0 : G) 1) := by
  have sm : p054_l25 (ball (0 : G) 1) :=
    ⟨isOpen_ball,fun p hp => ⟨_,p055_l11 p hp⟩⟩
  refine ⟨⟨isOpen_ball,(convex_ball _ _).isConnected ⟨_,mem_ball_self one_pos⟩⟩,sm,
    fun _ => isBounded_ball,fun p hp => ⟨sm,_,p055_l11 p hp,fun v _ hv => ?_⟩⟩
  rw [radial_hess,real_inner_self_eq_norm_sq]
  exact mul_pos two_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
abbrev StrongBall := example_2_2_8

theorem p059_l13 (x y : ℝ) (h : x^2 + y^2 = 1) :
    2*x*y + 2*y*(-x) = 0 ∧ 2*y^2 + 2*(-x)^2 = 2 ∧
    ∀ a b : ℝ, 2*x*a+2*y*b = 0 → ∃ t, a = t*y ∧ b = t*(-x) := by
  refine ⟨by ring,by nlinarith,fun a b e => ⟨a*y-b*x,?_,?_⟩⟩
  · linear_combination -a*h + x/2*e
  · linear_combination -b*h + y/2*e
abbrev CircleTangentBasis := p059_l13
end Ball

theorem p059_l60 (L : E →L[ℝ] ℝ) (x y : E) :
    L (L y • x - L x • y) = 0 := by simp [mul_comm]
abbrev PairedDerivativeField := @p059_l60

section Frame
variable {n : ℕ}

private def axis (i : Fin n) : Fin n → ℝ := Pi.single i 1

def pairedField (f : (Fin n → ℝ) → ℝ) (j i : Fin n) (x : Fin n → ℝ) :=
  fderiv ℝ f x (axis j) • axis i - fderiv ℝ f x (axis i) • axis j

-- Keep a full coefficient vector but force its pivot entry to zero.
theorem p059_l63 {f : (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)} {p : Fin n → ℝ}
    (h : p054_l20 ∞ M p f) :
    ∃ j : Fin n, (∀ i, ContDiffAt ℝ ∞ (pairedField f j i) p) ∧
      ∀ᶠ x in 𝓝 p, (∀ i, pairedField f j i x ∈ definition_2_2_3 f x) ∧
      ∀ v ∈ definition_2_2_3 f x, ∃! c : Fin n → ℝ,
        c j = 0 ∧ (∑ i, c i • pairedField f j i x) = v := by
  obtain ⟨d,ne,_⟩ := local_data h
  have pivot : ∃ j, fderiv ℝ f p (axis j) ≠ 0 := by
    by_contra! z
    apply ne
    ext v
    have ev : v = ∑ i, v i • axis i := by
      funext k; simp [axis,Finset.sum_apply,Pi.single_apply]
    rw [ev,map_sum]
    simp [z]
  obtain ⟨j,hj⟩ := pivot
  have dc : ContDiffAt ℝ ∞ (fderiv ℝ f) p := d.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have smooth (i : Fin n) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ f x (axis i)) p :=
    dc.clm_apply contDiffAt_const
  refine ⟨j,fun i => ((smooth j).smul contDiffAt_const).sub
    ((smooth i).smul contDiffAt_const),?_⟩
  filter_upwards [(smooth j).continuousAt.eventually_ne hj] with x hx
  let L := fderiv ℝ f x
  let F := fun i => pairedField f j i x
  have nz : L (axis j) ≠ 0 := hx
  have tangent (i) : L (F i) = 0 := p059_l60 L (axis i) (axis j)
  refine ⟨tangent,fun v hv => ?_⟩
  change L v = 0 at hv
  let S (c : Fin n → ℝ) := ∑ i, c i • F i
  have at_axis (c : Fin n → ℝ) (i : Fin n) (hi : i ≠ j) :
      S c i = c i * L (axis j) := by
    simp [S,F,pairedField,Finset.sum_apply,axis,Pi.single_apply,hi,hi.symm,L]
  let c (i : Fin n) := if i = j then 0 else v i / L (axis j)
  have agree (i) (hi : i ≠ j) : S c i = v i := by
    rw [at_axis c i hi]; simp [c,hi,nz]
  refine ⟨c,⟨by simp [c],?_⟩,?_⟩
  · have line : S c - v = (S c j - v j) • axis j := by
      funext i
      by_cases eq : i = j
      · simp [axis,eq]
      · simp [axis,Pi.single_apply,eq,agree i eq]
    have z := congrArg L line
    rw [map_sub,hv,sub_zero,map_smul,smul_eq_mul] at z
    have zero : L (S c) = 0 := by simp [S,map_sum,tangent]
    have e := (mul_eq_zero.mp (z.symm.trans zero)).resolve_right nz
    exact sub_eq_zero.mp (line.trans (by rw [e,zero_smul]))
  · rintro b ⟨bj,be⟩
    change S b = v at be
    funext i
    by_cases eq : i = j
    · simp [c,eq,bj]
    · rw [show c i = v i / L (axis j) by simp [c,eq],eq_div_iff nz,← at_axis b i eq,be]
abbrev PairedTangentFrame := @p059_l63
end Frame

-- The compact-sphere argument uses just the local defining equation,
-- so it applies unchanged on a coordinate patch.
lemma orientedCurvatureOpen [FiniteDimensional ℝ E] {U : Set E} {p : E} {r : E → ℝ}
    (h : oriented ∞ U p r) (hc : curvature true r p) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier U → oriented ∞ U x r ∧ curvature true r x := by
  obtain ⟨⟨_,V,hV,o,d,t⟩,sg⟩ := h
  have c := d.contDiffAt hV
  have dc : ContDiffAt ℝ 1 (fderiv ℝ r) p := c.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have near : ∀ᶠ x in 𝓝 p, ∀ v ∈ sphere (0 : E) 1,
      fderiv ℝ r x v ≠ 0 ∨ 0 < p058_l58 r x v v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    by_cases he : fderiv ℝ r p v = 0
    · have h0 : 0 < p058_l58 r p v v :=
        hc v he (by intro e; simp [e] at hv)
      have cc : ContinuousAt (fun z : E × E => p058_l58 r z.1 z.2 z.2) (p,v) :=
        (((dc.continuousAt_fderiv (by simp)).comp continuousAt_fst).clm_apply
          continuousAt_snd).clm_apply continuousAt_snd
      exact (cc.eventually (lt_mem_nhds h0)).mono fun _ h => Or.inr h
    · have cc : ContinuousAt (fun z : E × E => fderiv ℝ r z.1 z.2) (p,v) :=
        (dc.continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd
      exact (cc.eventually_ne he).mono fun _ h => Or.inl h
  filter_upwards [near,hV,eventually_eventually_nhds.mpr sg] with x hx xv xs
  intro xf
  refine ⟨⟨⟨xf,V,o.mem_nhds xv,o,d,t⟩,xs⟩,fun v hv ne => ?_⟩
  change fderiv ℝ r x v = 0 at hv
  have hn := norm_pos_iff.mpr ne
  have m : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    simp [norm_smul,hn.ne']
  have e := (hx _ m).resolve_left (by simp [hv])
  simp only [map_smul,smul_apply,smul_eq_mul] at e
  exact pos_of_mul_pos_right (pos_of_mul_pos_right e (by positivity)) (by positivity)

theorem exercise_2_2_5_openness [FiniteDimensional ℝ E] {U : Set E} {p : E}
    (h : definition_2_2_7 true U p) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier U → definition_2_2_7 true U x := by
  obtain ⟨sm,r,hr,hc⟩ := h
  filter_upwards [orientedCurvatureOpen hr hc] with x hx using fun xf =>
    ⟨sm,r,hx xf⟩
abbrev StrongCurvatureOpen := @exercise_2_2_5_openness

theorem p060_l14 (A : E ≃ᵃ[ℝ] E) (U : Set E) :
    Convex ℝ (A '' U) ↔ Convex ℝ U := by
  refine ⟨fun h => ?_,fun h => h.affine_image A.toAffineMap⟩
  have eq : A ⁻¹' (A '' U) = U := A.injective.preimage_image U
  rw [← eq]
  exact h.affine_preimage A.toAffineMap
abbrev GeometricAffineInvariance := @p060_l14

-- A change of coordinates may also change the norm. This lets us
-- pass from the finite product norm on ℂⁿ to Euclidean coordinates.
lemma pull_curvature {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃ₜ F) (L : E ≃L[ℝ] F)
    (smooth : ContDiff ℝ ∞ A) (da : ∀ x, HasFDerivAt A (L : E →L[ℝ] F) x)
    {p : E} {U : Set F} {strict : Bool} (h : definition_2_2_7 strict U (A p)) :
    definition_2_2_7 strict (A ⁻¹' U) p := by
  have e {r : F → ℝ} {x : E} (c : ContDiffAt ℝ ∞ r (A x)) :
      fderiv ℝ (r ∘ A) x = (fderiv ℝ r (A x)).comp (L : E →L[ℝ] F) :=
    ((c.differentiableAt (by simp)).hasFDerivAt.comp x (da x)).fderiv
  have orient {r : F → ℝ} {q : E} (hr : oriented ∞ U (A q) r) :
      oriented ∞ (A ⁻¹' U) q (r ∘ A) := by
    obtain ⟨⟨hp,V,hV,o,d,t⟩,sg⟩ := hr
    rw [oriented,← A.preimage_frontier,← A.preimage_closure]
    refine ⟨⟨hp,A ⁻¹' V,A.continuous.continuousAt.preimage_mem_nhds hV,
      o.preimage A.continuous,d.comp smooth.contDiffOn (fun _ hx => hx),
      fun x hx => ⟨?_,(t _ hx).2⟩⟩,A.continuous.continuousAt.eventually sg⟩
    rw [e (d.contDiffAt (o.mem_nhds hx))]
    intro he
    apply (t _ hx).1
    ext v
    simpa using congrArg (fun Q : E →L[ℝ] ℝ => Q (L.symm v)) he
  obtain ⟨sm,r,hr,cr⟩ := h
  refine ⟨⟨sm.1.preimage A.continuous,fun q hq => ?_⟩,r ∘ A,orient hr,?_⟩
  · rw [← A.preimage_frontier] at hq
    obtain ⟨g,hg⟩ := sm.2 _ hq
    exact ⟨_,orient hg⟩
  obtain ⟨_,V,hV,o,d,_⟩ := hr.1
  have eq : fderiv ℝ (r ∘ A) =ᶠ[𝓝 p]
      fun x => (fderiv ℝ r (A x)).comp (L : E →L[ℝ] F) := by
    filter_upwards [A.continuous.continuousAt.preimage_mem_nhds hV] with x hx
    exact e (d.contDiffAt (o.mem_nhds hx))
  have dc : ContDiffAt ℝ 1 (fderiv ℝ r) (A p) := (d.contDiffAt hV).fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have de := (dc.differentiableAt (by simp)).hasFDerivAt.comp p (da p)
  intro v hv ne
  change fderiv ℝ (r ∘ A) p v = 0 at hv
  rw [eq.self_of_nhds] at hv
  have hess : p058_l58 (r ∘ A) p v v = p058_l58 r (A p) (L v) (L v) := by
    unfold p058_l58
    erw [eq.fderiv_eq,(de.clm_comp (hasFDerivAt_const (L : E →L[ℝ] F) p)).fderiv]
    simp
  rw [hess]
  exact cr (L v) hv (by simpa using ne)

theorem exercise_2_2_8 (L : E ≃L[ℝ] E) (b p : E) (U : Set E) (strict : Bool) :
    definition_2_2_7 strict ((fun x => L x + b) ⁻¹' U) p ↔
      definition_2_2_7 strict U (L p + b) := by
  let A := L.toHomeomorph.trans (Homeomorph.addRight b)
  change definition_2_2_7 strict (A ⁻¹' U) p ↔ definition_2_2_7 strict U (A p)
  refine ⟨fun h => ?_,pull_curvature A L (L.contDiff.add contDiff_const)
    (fun x => L.hasFDerivAt.add_const b)⟩
  have ds : ContDiff ℝ ∞ A.symm := L.symm.contDiff.comp (show ContDiff ℝ ∞ (fun x : E => x + -b) by fun_prop)
  have de (x) : HasFDerivAt A.symm (L.symm : E →L[ℝ] E) x := by
    simpa using! L.symm.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (-b))
  have back := pull_curvature A.symm L.symm ds de (p := A p) (U := A ⁻¹' U)
    (strict := strict) (by simpa using h)
  rwa [show A.symm ⁻¹' (A ⁻¹' U) = U by ext; simp] at back
abbrev AffineCurvature := @exercise_2_2_8

-- A negative second derivative at a critical point gives a strict
-- local maximum. Equality at another nearby point would force another
-- zero of the derivative, whose zero here is isolated.
private lemma strictMaximumOnLine {g : ℝ → ℝ} (continuous : ContinuousAt g 0)
    (first : deriv g 0 = 0) (second : deriv (deriv g) 0 < 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t < g 0 := by
  have maximum : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0 :=
    isLocalMax_of_deriv_deriv_neg second first continuous
  have isolated : ∀ᶠ t in 𝓝[≠] (0 : ℝ), deriv g t ≠ 0 :=
    (differentiableAt_of_deriv_ne_zero second.ne).hasDerivAt.eventually_ne second.ne
  filter_upwards [maximum.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr maximum).filter_mono nhdsWithin_le_nhds,
    isolated] with t upper nearby nonzero
  refine upper.lt_of_ne fun equal => nonzero ?_
  have otherMaximum : IsLocalMax g t := nearby.mono fun _ h => h.trans_eq equal.symm
  exact otherMaximum.deriv_eq_zero

-- Supplied proof of Exercise 2.2.12. A negative tangent Hessian would
-- put both ends of a short chord inside U and its midpoint on ∂U.
theorem exercise_2_2_12 {U : Set E} (domain : Chapter00.p006_l08 U)
    (smooth : p054_l25 U) (convex : p048_l25 U) : p058_l55 false U := by
  refine ⟨domain,smooth,by simp,?_⟩
  intro p boundary
  obtain ⟨r,definer⟩ := smooth.2 p boundary
  refine ⟨smooth,r,definer,?_⟩
  intro v tangent _
  change fderiv ℝ r p v = 0 at tangent
  change 0 ≤ p058_l58 r p v v
  by_contra! negative
  let line (t : ℝ) := p + t • v
  have origin : line 0 = p := by simp [line]
  have velocity (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id' t).smul_const v).const_add p
  have approaches : Tendsto line (𝓝 0) (𝓝 p) := origin ▸ (velocity 0).continuousAt
  obtain ⟨regular,_,zero,_⟩ := local_data definer.1
  have once : ContDiffAt ℝ 1 r p := regular.of_le (by simp)
  have first : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (r ∘ line) (fderiv ℝ r (line t) v) t := by
    filter_upwards [approaches.eventually (once.eventually (by simp))] with t ht
    exact ht.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (velocity t)
  have second : HasDerivAt (deriv (r ∘ line)) (p058_l58 r p v v) 0 := by
    have gradientSmooth : ContDiffAt ℝ 1 (fderiv ℝ r) (line 0) := by
      rw [origin]
      exact regular.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have along := gradientSmooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 (velocity 0)
    have evaluated : HasDerivAt (fun t => fderiv ℝ r (line t) v) (p058_l58 r p v v) 0 := by
      simpa [Function.comp_def,p058_l58,origin] using along.clm_apply (hasDerivAt_const 0 v)
    exact evaluated.congr_of_eventuallyEq (first.mono fun _ ht => ht.deriv)
  have stationary : deriv (r ∘ line) 0 = 0 := by
    rw [first.self_of_nhds.deriv,origin,tangent]
  have strict := strictMaximumOnLine first.self_of_nhds.continuousAt stationary
    (second.deriv.trans_lt negative)
  have inside : ∀ᶠ t in 𝓝[≠] (0 : ℝ), line t ∈ U := by
    filter_upwards [strict,(approaches.eventually definer.2).filter_mono nhdsWithin_le_nhds]
      with t lower signs
    exact signs.1.mpr (by simpa [origin,zero] using lower)
  have reverse : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa [Pi.neg_def] using (hasDerivAt_id' (0 : ℝ)).neg.tendsto_nhdsNE (by norm_num)
  obtain ⟨t,plus,minus⟩ := (inside.and (reverse.eventually inside)).exists
  have midpointInside := Convex.midpoint_mem convex plus minus
  rw [midpoint_eq_smul_add,show line t + line (-t) = (2 : ℝ) • p by
    unfold line
    rw [neg_smul,two_smul]
    abel,invOf_smul_smul] at midpointInside
  exact boundary.2 (mem_interior_iff_mem_nhds.mpr (smooth.1.mem_nhds midpointInside))
abbrev GeometricConvexityImpliesBoundaryConvexity := @exercise_2_2_12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
