import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Inverse
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Levi
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter
open scoped Topology ContDiff

section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U M : Set E} {p u : E} {r s : E → ℝ}

private lemma normal_slope {k : WithTop ℕ∞} (h : p054_l20 k M p r) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ * r (p + t • v)) (𝓝[>] 0) (𝓝 (fderiv ℝ r p v)) := by
  obtain ⟨m,V,nh,_,_,reg⟩ := h
  obtain ⟨ne,eq⟩ := reg p (mem_of_mem_nhds nh)
  have d : DifferentiableAt ℝ r p := by
    by_contra bad
    exact ne (fderiv_zero_of_not_differentiableAt bad)
  have dl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have a : DifferentiableAt ℝ r (p + (0 : ℝ) • v) := by simpa using d
  simpa [Function.comp_def,eq.mp m,smul_eq_mul] using
    (a.hasFDerivAt.comp_hasDerivAt 0 dl).tendsto_slope_zero_right

private lemma regular_sides {k : WithTop ℕ∞} (h : p054_l20 k M p r) :
    ∃ v : E, ∀ᶠ t in 𝓝[>] (0 : ℝ), r (p + t • (-v)) < 0 ∧ 0 < r (p + t • v) := by
  have ⟨_,V,nh,_,_,reg⟩ := h
  have ne := (reg p (mem_of_mem_nhds nh)).1
  have hn : (fderiv ℝ r p).toLinearMap ≠ 0 :=
    fun e => ne (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨v,hv⟩ := LinearMap.surjective hn 1
  change fderiv ℝ r p v = 1 at hv
  have hi := normal_slope h v
  have lo := normal_slope h (-v)
  rw [hv] at hi
  rw [map_neg,hv] at lo
  refine ⟨v,?_⟩
  filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds zero_lt_one),
    lo.eventually (gt_mem_nhds neg_one_lt_zero)] with t ht a b
  have pos := inv_pos.mpr (show 0 < t from ht)
  exact ⟨lt_of_not_ge fun he => b.not_ge (mul_nonneg pos.le he),
    (mul_pos_iff_of_pos_left pos).mp a⟩

theorem p054_l42 {k : WithTop ℕ∞} (h : p054_l20 k M p r) :
    (∃ v : E, ∀ᶠ t in 𝓝[>] (0 : ℝ), r (p + t • (-v)) < 0 ∧ 0 < r (p + t • v)) ∧
    ∃ V : Set ℝ, IsOpen V ∧ definition_2_2_1 ∞ (frontier V) ∧ ¬ p054_l25 V := by
  let V : Set ℝ := {0}ᶜ
  have o : IsOpen V := isClosed_singleton.isOpen_compl
  have c : closure V = univ := closure_compl_singleton _
  have f : frontier V = {0} := by rw [frontier,c,o.interior_eq]; simp [V]
  refine ⟨regular_sides h,V,o,?_,?_⟩
  · rw [f]
    rintro x (hx : x = 0)
    subst x
    refine ⟨id,rfl,univ,univ_mem,isOpen_univ,contDiff_id.contDiffOn,fun y _ => ⟨?_,Iff.rfl⟩⟩
    intro bad
    have e := DFunLike.congr_fun bad 1
    simp [fderiv_id] at e
  · intro sm
    obtain ⟨g,level,side⟩ := sm.2 0 (by rw [f]; rfl)
    obtain ⟨v,s⟩ := regular_sides level
    have l : Tendsto (fun t : ℝ => (0 : ℝ) + t • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    obtain ⟨t,ht,hs⟩ := (s.and (l.eventually side)).exists
    exact hs.2.mpr ht.2 (by rw [c]; exact mem_univ _)
abbrev RegularLevelSides := @p054_l42

private lemma definer_near (h : p054_l20 ∞ M p r) :
    ∀ᶠ x in 𝓝 p, x ∈ M → p054_l20 ∞ M x r := by
  obtain ⟨_,V,hV,o,d,k⟩ := h
  filter_upwards [hV] with x hx using fun m => ⟨m,V,o.mem_nhds hx,o,d,k⟩

lemma normal_factor (h : oriented ∞ U p r) (k : oriented ∞ U p s)
    (hu : fderiv ℝ r p u = 1) : 0 < fderiv ℝ s p u := by
  have ne : fderiv ℝ s p u ≠ 0 := by
    intro e
    have t : u ∈ definition_2_2_3 s p := e
    rw [← exercise_2_2_3 h.1 k.1] at t
    exact one_ne_zero (hu.symm.trans t)
  let l (t : ℝ) := p + t • u
  have lim : Tendsto l (𝓝[>] 0) (𝓝 p) := by
    simpa [l] using (show Continuous l by unfold l; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have pos := normal_slope h.1 u
  rw [hu] at pos
  apply lt_of_le_of_ne _ ne.symm
  apply ge_of_tendsto (normal_slope k.1 u)
  filter_upwards [self_mem_nhdsWithin,pos.eventually (lt_mem_nhds zero_lt_one),
    lim.eventually h.2,lim.eventually k.2] with t ht hr a b
  have pt := inv_pos.mpr (show 0 < t from ht)
  exact (mul_pos pt (b.2.mp (a.2.mpr ((mul_pos_iff_of_pos_left pt).mp hr)))).le

-- The normal covectors are proportional along the boundary. Differentiate
-- their two-by-two minors there, without dividing functions off the boundary.
lemma tangentHessianScale (h : p054_l20 ∞ M p r) (k : p054_l20 ∞ M p s)
    (hu : fderiv ℝ r p u = 1) (v : E) (hv : v ∈ definition_2_2_3 r p)
    (w : E) (hw : w ∈ definition_2_2_3 r p) :
    p058_l58 s p v w = fderiv ℝ s p u * p058_l58 r p v w := by
  let A (f : E → ℝ) (y : E) (x : E) := fderiv ℝ f x y
  have d {f : E → ℝ} (hf : p054_l20 ∞ M p f) (y : E) :
      HasFDerivAt (A f y) ((p058_l58 f p).flip y) p := by
    have c : ContDiffAt ℝ 1 (fderiv ℝ f) p := (local_data hf).1.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    simpa [A,p058_l58] using
      (c.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const y p)
  have det := ((d h u).mul (d k w)).sub ((d h w).mul (d k u))
  have t := tangent_of_vanish h hv det.differentiableAt (by
    filter_upwards [definer_near h,definer_near k] with x hx hy
    intro m
    have a : fderiv ℝ r x u • w - fderiv ℝ r x w • u ∈ definition_2_2_3 r x :=
      p059_l60 _ w u
    rw [exercise_2_2_3 (hx m) (hy m)] at a
    change fderiv ℝ s x _ = 0 at a
    simpa [A,smul_eq_mul] using a)
  have sw := hw
  rw [exercise_2_2_3 h k] at sw
  change fderiv ℝ s p w = 0 at sw
  change fderiv ℝ r p w = 0 at hw
  rw [det.fderiv] at t
  simpa [A,hu,hw,sw,smul_eq_mul,sub_eq_zero] using t

lemma tangent_hessian_factor (h : oriented ∞ U p r) (k : oriented ∞ U p s) :
    ∃ a : ℝ, 0 < a ∧ ∀ v ∈ definition_2_2_3 r p, ∀ w ∈ definition_2_2_3 r p,
      p058_l58 s p v w = a * p058_l58 r p v w := by
  have ne := (local_data h.1).2.1
  have hn : (fderiv ℝ r p).toLinearMap ≠ 0 :=
    fun e => ne (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨u,hu⟩ := LinearMap.surjective hn 1
  change fderiv ℝ r p u = 1 at hu
  exact ⟨_,normal_factor h k hu,tangentHessianScale h.1 k.1 hu⟩

lemma scale_test {a b : ℝ} (ha : 0 < a) (strong : Bool) :
    test strong (a*b) ↔ test strong b := by
  cases strong <;> simp [test,mul_nonneg_iff_of_pos_left ha,mul_pos_iff_of_pos_left ha]

theorem exercise_2_2_4 (h : oriented ∞ U p r) (k : oriented ∞ U p s) (strong : Bool) :
    curvature strong r p ↔ curvature strong s p := by
  obtain ⟨a,ha,e⟩ := tangent_hessian_factor h k
  unfold curvature
  rw [← exercise_2_2_3 h.1 k.1]
  exact forall_congr' fun v => forall_congr' fun hv => forall_congr' fun _ => by
    rw [e v hv v hv,scale_test ha]
abbrev IntrinsicCurvature := @exercise_2_2_4
end Real

section Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {p : E} {r s : E → ℝ}

-- Positive and negative indices are maximal dimensions of definite
-- complex subspaces. The zero index measures the radical, not an
-- arbitrary isotropic subspace of an indefinite form.
private def indexSpace (r : E → ℝ) (p : E) (sign : Ordering) (W : Submodule ℂ E) :=
  (W : Set E) ⊆ p064_l110 r p ∧
    ∀ v ∈ W, v ≠ 0 → match sign with
    | .lt => (p066_l90 r p v v).re < 0
    | .eq => ∀ w ∈ p064_l110 r p, p066_l90 r p v w = 0
    | .gt => 0 < (p066_l90 r p v v).re

def leviIndex [FiniteDimensional ℂ E] (r : E → ℝ) (p : E) (sign : Ordering) :=
  sSup {n : ℕ | ∃ W : Submodule ℂ E, indexSpace r p sign W ∧ Module.finrank ℂ W = n}

theorem proposition_2_3_6 [FiniteDimensional ℂ E] (h : oriented ∞ U p r)
    (k : oriented ∞ U p s) :
    p064_l110 r p = p064_l110 s p ∧
    (∃ a : ℝ, 0 < a ∧ ∀ v ∈ p064_l110 r p, ∀ w ∈ p064_l110 r p,
      p066_l90 s p v w = a * p066_l90 r p v w) ∧
    leviIndex r p = leviIndex s p ∧ ∀ strict, leviTest strict r p ↔ leviTest strict s p := by
  have tg : p064_l110 r p = p064_l110 s p := by
    ext v
    change (v ∈ definition_2_2_3 r p ∧ Complex.I • v ∈ definition_2_2_3 r p) ↔
      (v ∈ definition_2_2_3 s p ∧ Complex.I • v ∈ definition_2_2_3 s p)
    rw [exercise_2_2_3 h.1 k.1]
  obtain ⟨a,ha,e⟩ := tangent_hessian_factor h k
  have eq (v) (hv : v ∈ p064_l110 r p) (w) (hw : w ∈ p064_l110 r p) :
      p066_l90 s p v w = a * p066_l90 r p v w := by
    simp [p066_l90,p067_l08,p063_l03,e v hv.1 w hw.1,e _ hv.2 w hw.1,
      e v hv.1 _ hw.2,e _ hv.2 _ hw.2]
    ring
  have real (v) (hv : v ∈ p064_l110 r p) :
      (p066_l90 s p v v).re = a * (p066_l90 r p v v).re := by
    rw [eq v hv v hv]; simp
  refine ⟨tg,⟨a,ha,eq⟩,?_,fun strict => ?_⟩
  · have same (sign : Ordering) (W : Submodule ℂ E) :
        indexSpace r p sign W ↔ indexSpace s p sign W := by
      unfold indexSpace
      rw [← tg]
      apply and_congr_right
      intro sub
      refine forall_congr' fun v => forall_congr' fun hv => forall_congr' fun _ => ?_
      cases sign with
      | lt =>
        change (p066_l90 r p v v).re < 0 ↔ (p066_l90 s p v v).re < 0
        rw [real v (sub hv),← not_le,← not_le,mul_nonneg_iff_of_pos_left ha]
      | gt =>
        change 0 < (p066_l90 r p v v).re ↔ 0 < (p066_l90 s p v v).re
        rw [real v (sub hv),mul_pos_iff_of_pos_left ha]
      | eq =>
        refine forall_congr' fun w => forall_congr' fun hw => ?_
        rw [eq v (sub hv) w hw,mul_eq_zero]
        simp [ha.ne']
    funext sign
    simp only [leviIndex,same]
  · constructor
    · intro t v ne
      have hv := tg.symm.subset v.property
      rw [p066_l71,real _ hv,scale_test ha]
      exact t ⟨v,hv⟩ ne
    · intro t v ne
      have hv := tg.subset v.property
      have u := t ⟨v,hv⟩ ne
      change test strict (p066_l90 s p v.val v.val).re at u
      rw [real _ v.property,scale_test ha] at u
      exact u
abbrev IntrinsicLeviInertia := @proposition_2_3_6

abbrev exercise_2_3_8 := @proposition_2_3_6
abbrev DefinerIndependentLeviTests := @exercise_2_3_8
end Complex

section MixedPullback

open Complex
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {p : E} {q : F}
  {f : E → F} {r : F → ℝ} {u : E → ℝ}

-- Differentiate the product of the two first derivatives. Keeping the
-- complex derivative of f visible makes its second derivative bilinear
-- over ℂ, even though the defining function takes real values.
lemma holomorphicHessianChain (hol : ContDiffAt ℂ 2 f p)
    (smooth : ContDiffAt ℝ 2 r (f p)) (v w : E) :
    p058_l58 (r ∘ f) p v w =
      fderiv ℝ r (f p) (fderiv ℂ (fderiv ℂ f) p v w) +
      p058_l58 r (f p) (fderiv ℂ f p v) (fderiv ℂ f p w) := by
  let restrict := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  have d := hol.differentiableAt (by norm_num)
  have first : fderiv ℝ (r ∘ f) =ᶠ[𝓝 p] fun z =>
      (fderiv ℝ r (f z)).comp (restrict (fderiv ℂ f z)) := by
    filter_upwards [hol.eventually (by simp),
      d.continuousAt.eventually (smooth.eventually (by simp))] with z hz hr
    exact ((hr.differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hz.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ)).fderiv
  have gradient : ContDiffAt ℝ 1 (fderiv ℝ r) (f p) := smooth.fderiv_right (by norm_num)
  have tangent : ContDiffAt ℂ 1 (fderiv ℂ f) p := hol.fderiv_right (by norm_num)
  have left := gradient.differentiableAt_one.hasFDerivAt.comp p (d.hasFDerivAt.restrictScalars ℝ)
  have right := restrict.hasFDerivAt.comp p
    (tangent.differentiableAt_one.hasFDerivAt.restrictScalars ℝ)
  unfold p058_l58
  erw [first.fderiv_eq,(left.clm_comp right).fderiv]
  rfl

lemma mixedHessianChain (hol : ContDiffAt ℂ 2 f p)
    (smooth : ContDiffAt ℝ 2 r (f p)) (v w : E) :
    p066_l90 (r ∘ f) p v w = p066_l90 r (f p) (fderiv ℂ f p v) (fderiv ℂ f p w) := by
  simp [p066_l90, p067_l08, p063_l03, holomorphicHessianChain hol smooth, J_sq]
  ring

-- A subspace on which the form is definite travels with its image.
-- For the radical we must also pull every test vector back.
private lemma transportIndexSpace (D : E ≃ₗ[ℂ] F)
    (tangents : ∀ v, v ∈ p064_l110 u p ↔ D v ∈ p064_l110 r q)
    (pullback : ∀ v w, p066_l90 u p v w = p066_l90 r q (D v) (D w))
    (sign : Ordering) (k : ℕ)
    (witness : ∃ W : Submodule ℂ E, indexSpace u p sign W ∧ Module.finrank ℂ W = k) :
    ∃ W : Submodule ℂ F, indexSpace r q sign W ∧ Module.finrank ℂ W = k := by
  obtain ⟨W,⟨sub,form⟩,dim⟩ := witness
  refine ⟨W.map D.toLinearMap,⟨?_,?_⟩,(D.finrank_map_eq W).trans dim⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (tangents v).mp (sub hv)
  · rintro _ ⟨v,hv,rfl⟩ ne
    have value := form v hv (fun e => ne (e ▸ map_zero D.toLinearMap))
    cases sign with
    | lt | gt => simpa only [pullback, LinearEquiv.coe_coe] using value
    | eq =>
      intro y hy
      obtain ⟨w,rfl⟩ := D.surjective y
      have zero := value w ((tangents w).mpr hy)
      rw [pullback] at zero
      exact zero

lemma transportLeviForm [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (D : E ≃ₗ[ℂ] F)
    (tangents : ∀ v, v ∈ p064_l110 u p ↔ D v ∈ p064_l110 r q)
    (pullback : ∀ v w, p066_l90 u p v w = p066_l90 r q (D v) (D w)) :
    leviIndex u p = leviIndex r q ∧ ∀ strict, leviTest strict u p ↔ leviTest strict r q := by
  constructor
  · funext sign
    unfold leviIndex
    congr 1
    ext k
    exact ⟨transportIndexSpace D tangents pullback sign k,
      transportIndexSpace D.symm
        (fun y => by simpa using (tangents (D.symm y)).symm)
        (fun y z => by simpa using (pullback (D.symm y) (D.symm z)).symm) sign k⟩
  · intro strict
    constructor
    · intro good y ne
      have back : D.symm y.val ∈ p064_l110 u p :=
        (tangents _).mpr (by rw [D.apply_symm_apply]; exact y.property)
      have value := good ⟨_,back⟩ ((map_ne_zero_iff D.symm D.symm.injective).mpr ne)
      simpa only [p066_l71,pullback,LinearEquiv.apply_symm_apply] using value
    · intro good x ne
      have value := good ⟨D x.val,(tangents x.val).mp x.property⟩
        ((map_ne_zero_iff D D.injective).mpr ne)
      rw [p066_l71,pullback]
      exact value

theorem p071_l207 [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hol : ContDiffAt ℂ 2 f p) (smooth : ContDiffAt ℝ 2 r (f p)) :
    (∀ v w, p066_l90 (r ∘ f) p v w =
      p066_l90 r (f p) (fderiv ℂ f p v) (fderiv ℂ f p w)) ∧
    ∀ D : E ≃ₗ[ℂ] F, (∀ v, D v = fderiv ℂ f p v) →
      (∀ v, v ∈ p064_l110 (r ∘ f) p ↔ D v ∈ p064_l110 r (f p)) ∧
      leviIndex (r ∘ f) p = leviIndex r (f p) ∧
      ∀ strict, leviTest strict (r ∘ f) p ↔ leviTest strict r (f p) := by
  refine ⟨mixedHessianChain hol smooth,fun D jet => ?_⟩
  have tangents (v : E) : v ∈ p064_l110 (r ∘ f) p ↔ D v ∈ p064_l110 r (f p) := by
    have first := ((smooth.differentiableAt (by norm_num)).hasFDerivAt.comp p
      ((hol.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ)).fderiv
    simp [p064_l110, first, jet]
  refine ⟨tangents,transportLeviForm D tangents (fun v w => ?_)⟩
  rw [jet,jet,mixedHessianChain hol smooth]

abbrev HolomorphicMixedHessian := @p071_l207

end MixedPullback

section PurePullback

open Complex Chapter01
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : E} {f : E → E} {r : E → ℝ}

-- With conjugation on the first argument, the (z,z) block uses the
-- second type for the row and the first type for the column.
def pureHessian (r : E → ℝ) (p v w : E) :=
  p067_l08 r p (p063_l03 true v) (p063_l03 false w) / 4

def conjugateHessian (r : E → ℝ) (p v w : E) :=
  p067_l08 r p (p063_l03 false v) (p063_l03 true w) / 4

lemma oppositePureBlock (r : E → ℝ) (p v w : E) :
    conjugateHessian r p v w = star (pureHessian r p v w) := by
  simp [conjugateHessian,pureHessian,p067_l08,p063_l03]
  ring

private def complexGradient (r : E → ℝ) (p : E) : E →L[ℂ] ℂ :=
  StrongDual.extendRCLike (fderiv ℝ r p)

private lemma gradientValue (r : E → ℝ) (p v : E) :
    complexGradient r p v = (fderiv ℝ r p v : ℂ) - I * (fderiv ℝ r p (I • v) : ℂ) := rfl

lemma pureHessianChain (hol : ContDiffAt ℂ 2 f p) (smooth : ContDiffAt ℝ 2 r (f p))
    (v w : E) :
    pureHessian (r ∘ f) p v w =
      pureHessian r (f p) (fderiv ℂ f p v) (fderiv ℂ f p w) +
        complexGradient r (f p) (fderiv ℂ (fderiv ℂ f) p v w) / 2 := by
  simp [pureHessian,p067_l08,p063_l03,holomorphicHessianChain hol smooth,gradientValue,J_sq]
  ring

-- Extending the real second derivative in each variable gives the
-- complex bilinear form represented by the pure block.
private lemma splitComplexScalar {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (c : ℂ) (y : G) : c • y = c.re • y + c.im • I • y := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul, re_add_im]

private def complexPart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℝ] F) : E →L[ℂ] F where
  toFun x := L x - I • L (I • x)
  map_add' x y := by simp [smul_add]; abel
  map_smul' c x := by
    rw [splitComplexScalar c x, RingHom.id_apply, splitComplexScalar c]
    simp only [smul_add, smul_sub, smul_comm I c.re, smul_comm I c.im, J_sq, map_add,
      map_smul, map_neg, smul_neg]
    abel
  cont := by fun_prop

private def pureForm (r : E → ℝ) (p : E) : E →L[ℂ] E →L[ℂ] ℂ :=
  (4 : ℂ)⁻¹ • complexPart
    ((StrongDual.extendRCLikeL (𝕜 := ℂ) (F := E)).toContinuousLinearMap.comp (p058_l58 r p))

private lemma pureForm_apply (r : E → ℝ) (p v w : E) :
    pureForm r p v w = pureHessian r p v w := by
  let H := p058_l58 r p
  change (4 : ℂ)⁻¹ * (((H v w : ℂ) - I * (H v (I • w) : ℂ)) -
    I * ((H (I • v) w : ℂ) - I * (H (I • v) (I • w) : ℂ))) = _
  simp [pureHessian,p067_l08,p063_l03,H]
  ring_nf
  rw [I_sq]
  ring

private lemma pureForm_symm (smooth : ContDiffAt ℝ 2 r p) (v w : E) :
    pureForm r p v w = pureForm r p w v := by
  have symm : ∀ x y, p058_l58 r p x y = p058_l58 r p y x :=
    smooth.isSymmSndFDerivAt (by simp)
  simp [pureForm_apply,pureHessian,p067_l08,p063_l03,symm]
  ring

private def quadraticCorrection (p b : E) (B : E →L[ℂ] E →L[ℂ] ℂ) (x : E) :=
  x + B (x - p) (x - p) • b

private lemma correctionDerivatives (p b : E) (B : E →L[ℂ] E →L[ℂ] ℂ)
    (symm : ∀ v w, B v w = B w v) :
    fderiv ℂ (quadraticCorrection p b B) p = ContinuousLinearMap.id ℂ E ∧
    ∀ v w, fderiv ℂ (fderiv ℂ (quadraticCorrection p b B)) p v w = (2 * B v w) • b := by
  let T := ((ContinuousLinearMap.smulRightL ℂ E E).flip b).comp ((2 : ℂ) • B)
  have first : fderiv ℂ (quadraticCorrection p b B) =
      fun x => ContinuousLinearMap.id ℂ E + T (x - p) := by
    funext x
    have shift : HasFDerivAt (fun y => y - p) (ContinuousLinearMap.id ℂ E) x :=
      hasFDerivAt_sub_const p
    have quad := ((B.hasFDerivAt.comp x shift).clm_apply shift).smul_const b
    have sum := (hasFDerivAt_id (𝕜 := ℂ) x).add quad
    change fderiv ℂ (fun y => y + B (y - p) (y - p) • b) x = _
    erw [sum.fderiv]
    ext v
    simp [T, symm, two_smul, add_smul, sub_smul]
  constructor
  · simp [first]
  · intro v w
    have shift : HasFDerivAt (fun y => y - p) (ContinuousLinearMap.id ℂ E) p :=
      hasFDerivAt_sub_const p
    erw [first,((T.hasFDerivAt.comp p shift).const_add (ContinuousLinearMap.id ℂ E)).fderiv]
    rfl

private lemma unitGradientVector (regular : fderiv ℝ r p ≠ 0) :
    ∃ b, complexGradient r p b = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, fderiv ℝ r p x ≠ 0 := by
    by_contra! h
    exact regular (ContinuousLinearMap.ext h)
  have ne : complexGradient r p x ≠ 0 := by
    intro zero
    apply hx
    simpa [gradientValue] using congrArg Complex.re zero
  exact ⟨(complexGradient r p x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ne]⟩

-- An identity first derivative keeps the first summand of the chain
-- rule fixed. The quadratic correction adds the desired difference.
theorem p071_l03 [FiniteDimensional ℂ E] (smooth : ContDiffAt ℝ 2 r p)
    (regular : fderiv ℝ r p ≠ 0) (target : E →L[ℂ] E →L[ℂ] ℂ)
    (symm : ∀ v w, target v w = target w v) :
    ∃ f : E → E, ContDiff ℂ 2 f ∧ f p = p ∧ fderiv ℂ f p = ContinuousLinearMap.id ℂ E ∧
      (∃ g : E → E, (∀ᶠ x in 𝓝 p, g (f x) = x) ∧
        ∀ᶠ y in 𝓝 p, f (g y) = y ∧ DifferentiableAt ℂ g y) ∧
      ∀ v w, pureHessian (r ∘ f) p v w = target v w ∧
        conjugateHessian (r ∘ f) p v w = star (target v w) := by
  obtain ⟨b,unit⟩ := unitGradientVector regular
  let B := target - pureForm r p
  have symmetric (v w) : B v w = B w v := by simp [B,symm,pureForm_symm smooth]
  let f := quadraticCorrection p b B
  have hol : ContDiff ℂ 2 f := by unfold f quadraticCorrection; fun_prop
  have fixed : f p = p := by simp [f,quadraticCorrection]
  obtain ⟨first,second⟩ := correctionDerivatives p b B symmetric
  refine ⟨f,hol,fixed,first,?_,?_⟩
  · have derivative : HasFDerivAt f (ContinuousLinearMap.id ℂ E) p := by
      rw [← first]
      exact (hol.differentiable (by norm_num) p).hasFDerivAt
    have inv := local_inverse isOpen_univ (hol.differentiable (by norm_num)).differentiableOn
      (mem_univ p) derivative (fun _ _ h => h)
    rwa [fixed] at inv
  · intro v w
    have eq : pureHessian (r ∘ f) p v w = target v w := by
      rw [pureHessianChain hol.contDiffAt (by rwa [fixed]),fixed,first,second,map_smul,unit]
      simp [B,pureForm_apply]
    exact ⟨eq,by rw [oppositePureBlock,eq]⟩

abbrev PrescribedPureHessian := @p071_l03

-- Exercise 2.3.12 uses the smooth function of the preceding discussion
-- on p. 70. The two derivatives used here suffice.
theorem exercise_2_3_12 [FiniteDimensional ℂ E] (smooth : ContDiffAt ℝ 2 r p)
    (regular : fderiv ℝ r p ≠ 0) :
    ∃ f g : E → E, Differentiable ℂ f ∧ f p = p ∧
      fderiv ℂ f p = ContinuousLinearMap.id ℂ E ∧
      (∀ᶠ x in 𝓝 p, g (f x) = x) ∧
      (∀ᶠ y in 𝓝 p, f (g y) = y ∧ DifferentiableAt ℂ g y) ∧
      ∀ v w, pureHessian (r ∘ f) p v w = 0 ∧ conjugateHessian (r ∘ f) p v w = 0 ∧
        p066_l90 (r ∘ f) p v w = p066_l90 r p v w := by
  obtain ⟨f,hol,fixed,first,⟨g,left,right⟩,blocks⟩ :=
    p071_l03 smooth regular 0 (fun _ _ => rfl)
  refine ⟨f,g,hol.differentiable (by norm_num),fixed,first,left,right,fun v w => ?_⟩
  obtain ⟨pure,conjugate⟩ := blocks v w
  refine ⟨pure,by simpa using conjugate,?_⟩
  rw [mixedHessianChain hol.contDiffAt (by rwa [fixed]), fixed, first]
  rfl

abbrev EliminatePureHessians := @exercise_2_3_12

end PurePullback

section TangentSquare

open Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : E} {r : E → ℝ}

-- Reconstruct the real second derivative from the two blocks.
private lemma splitHessian (u : E → ℝ) (p v : E) :
    p058_l58 u p v v = 2 * ((pureHessian u p v v).re + (p066_l90 u p v v).re) := by
  rw [p068_l03]
  simp [pureHessian,p067_l08,p063_l03]
  ring

-- The real part of the mixed form, with the first variable fixed.
private def mixedRow (r : E → ℝ) (p w : E) : E →L[ℝ] ℝ :=
  let J := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  (4 : ℝ)⁻¹ • (p058_l58 r p w + (p058_l58 r p (I • w)).comp J)

private lemma mixedRow_apply (r : E → ℝ) (p w v : E) :
    mixedRow r p w v = (p058_l58 r p w v + p058_l58 r p (I • w) (I • v)) / 4 := by
  rw [div_eq_inv_mul]
  rfl

private lemma subtractDirection (smooth : ContDiffAt ℝ 2 r p) (v w : E) (t : ℝ) :
    (p066_l90 r p (v - t • w) (v - t • w)).re =
      (p066_l90 r p v v).re - 2 * t * mixedRow r p w v + t^2 * mixedRow r p w w := by
  have symm : ∀ x y, p058_l58 r p x y = p058_l58 r p y x :=
    smooth.isSymmSndFDerivAt (by simp)
  rw [p068_l03,p068_l03,mixedRow_apply,mixedRow_apply]
  simp [smul_sub,smul_comm I t,smul_eq_mul,symm]
  ring

-- The missing real tangent direction w is normalized by dr(iw) = 1.
-- On real tangents i times the complex gradient is the real coordinate t.
-- Remove the mixed terms containing t and leave the positive square t².
private def squareTarget (r : E → ℝ) (p w : E) : E →L[ℂ] E →L[ℂ] ℂ :=
  let a := I • complexGradient r p
  let m : E →L[ℂ] ℂ := StrongDual.extendRCLike (mixedRow r p w)
  (1 + (mixedRow r p w w : ℂ)) • a.smulRight a - (a.smulRight m + m.smulRight a)

private lemma squareTarget_symm (r : E → ℝ) (p w x y : E) :
    squareTarget r p w x y = squareTarget r p w y x := by
  simp only [squareTarget,sub_apply,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

private lemma squareTarget_re (v w : E) (t : ℝ) (hv : fderiv ℝ r p v = 0)
    (ht : fderiv ℝ r p (I • v) = t) :
    (squareTarget r p w v v).re =
      (1 + mixedRow r p w w) * t^2 - 2 * t * mixedRow r p w v := by
  have coord : I * complexGradient r p v = (t : ℂ) := by
    rw [gradientValue,hv,ht,ofReal_zero,zero_sub,mul_neg,← mul_assoc,I_mul_I]
    ring
  let m : E →L[ℂ] ℂ := StrongDual.extendRCLike (mixedRow r p w)
  have re (x : E) : (m x).re = mixedRow r p w x := by
    change ((mixedRow r p w x : ℂ) - I * (mixedRow r p w (I • x) : ℂ)).re = _
    simp
  change ((1 + (mixedRow r p w w : ℂ)) * (I * complexGradient r p v * (I * complexGradient r p v))
    - (I * complexGradient r p v * m v + m v * (I * complexGradient r p v))).re = _
  simp [coord,re]
  ring

lemma convexifyingCorrection [FiniteDimensional ℂ E] {strict : Bool}
    (smooth : ContDiffAt ℝ 2 r p) (regular : fderiv ℝ r p ≠ 0)
    (positive : leviTest strict r p) :
    ∃ f : E → E, ContDiff ℂ 2 f ∧ f p = p ∧ fderiv ℂ f p = ContinuousLinearMap.id ℂ E ∧
      curvature strict (r ∘ f) p := by
  obtain ⟨b,unit⟩ := unitGradientVector regular
  have normal : fderiv ℝ r p b = 1 := by simpa [gradientValue] using congrArg Complex.re unit
  have cross : fderiv ℝ r p (I • b) = 0 := by simpa [gradientValue] using congrArg Complex.im unit
  let w := -(I • b)
  have tangent : fderiv ℝ r p w = 0 := by simp [w,cross]
  have transverse : fderiv ℝ r p (I • w) = 1 := by simp [w,J_sq,normal]
  obtain ⟨f,hol,fixed,first,_,blocks⟩ :=
    p071_l03 smooth regular (squareTarget r p w) (squareTarget_symm r p w)
  refine ⟨f,hol,fixed,first,?_⟩
  intro v hv ne
  change fderiv ℝ (r ∘ f) p v = 0 at hv
  have atImage : ContDiffAt ℝ 2 r (f p) := by rwa [fixed]
  rw [((atImage.differentiableAt (by norm_num)).hasFDerivAt.comp p
    ((hol.differentiable (by norm_num) p).hasFDerivAt.restrictScalars ℝ)).fderiv,fixed,first] at hv
  change fderiv ℝ r p v = 0 at hv
  let t := fderiv ℝ r p (I • v)
  let u := v - t • w
  have complexTangent : u ∈ p064_l110 r p := by
    simp [p064_l110,u,hv,tangent,smul_sub,smul_comm I t,transverse,t]
  have value : p058_l58 (r ∘ f) p v v = 2 * ((p066_l90 r p u u).re + t^2) := by
    rw [splitHessian,(blocks v v).1,squareTarget_re v w t hv rfl,
      mixedHessianChain hol.contDiffAt atImage,fixed,first]
    unfold u
    rw [subtractDirection smooth]
    simp only [ContinuousLinearMap.id_apply]
    ring
  rw [value]
  by_cases zero : u = 0
  · have nz : t ≠ 0 := by
      intro e
      apply ne
      simpa [u,e] using zero
    have origin : (p066_l90 r p u u).re = 0 := by simp [zero,p068_l03]
    rw [origin,zero_add]
    cases strict <;> simp [test] <;> positivity
  · have sign : test strict (p066_l90 r p u u).re := positive ⟨u,complexTangent⟩ zero
    cases strict <;> simp [test] at sign ⊢ <;> positivity

end TangentSquare

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
