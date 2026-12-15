import Zorich.MathematicalAnalysis1.Chapter08.Rules
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics
open scoped RealInnerProductSpace ContDiff
variable {m n : ℕ} {x : Point m}

structure Based (x : Point m) where
  curve : ℝ → Point m
  base : curve 0 = x
  smooth : ContDiff ℝ ∞ curve

def speed (c : Based x) := deriv c.curve 0
def close (a b : Based x) := (fun t => dist (a.curve t) (b.curve t)) =o[𝓝 0] (fun t => t)

lemma pathJet (a : Based x) : (fun t : ℝ => a.curve t - x - t • speed a) =o[𝓝 0] (fun t => t) := by
  simpa [speed,a.base] using hasDerivAt_iff_isLittleO_nhds_zero.mp
    ((a.smooth.differentiable (by simp) 0).hasDerivAt)

lemma close_iff (a b : Based x) : close a b ↔ speed a = speed b := by
  simp only [close,dist_eq_norm,isLittleO_norm_left]
  constructor
  · intro h
    have e : HasDerivAt a.curve (speed b) 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      convert! h.add (pathJet b) using 1
      funext t; simp [a.base]; abel
    exact e.deriv
  · intro h
    have z := (pathJet a).sub (pathJet b)
    simpa [h,sub_sub_sub_cancel_right] using z

-- 468:37-40 On smooth paths based at x, little-o separation is an equivalence relation.
theorem exercise_8_3_1_a : Equivalence (close (x := x)) := by
  exact ⟨fun a => (close_iff a a).mpr rfl,fun {a b} h => (close_iff b a).mpr ((close_iff a b).mp h).symm,fun {a b c} h k => (close_iff a c).mpr (((close_iff a b).mp h).trans ((close_iff b c).mp k))⟩

def germs (x : Point m) : Setoid (Based x) := ⟨close,exercise_8_3_1_a⟩
def ray (x v : Point m) : Based x := ⟨fun t => x + t • v,by simp,by fun_prop⟩
lemma ray_speed (v : Point m) : speed (ray x v) = v := by
  simpa [speed,ray] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).deriv

-- 468:41-43 Velocity identifies the quotient with the tangent space; straight lines supply the inverse.
def exercise_8_3_1_b (x : Point m) : Quotient (germs x) ≃ Point m where
  toFun := Quotient.lift speed (fun a b h => (close_iff a b).mp h)
  invFun v := Quotient.mk _ (ray x v)
  left_inv := by intro c; induction c using Quotient.inductionOn with
    | _ a => exact Quotient.sound ((close_iff _ _).mpr (ray_speed _))
  right_inv := ray_speed

-- 468:44-47 Transport addition and scalar multiplication by the velocity bijection.
def exercise_8_3_1_c (a b : Quotient (germs x)) (r : ℝ) :=
  let e := exercise_8_3_1_b x
  (e.symm (e a + e b),e.symm (r • e a))

-- 468:48-49 Any differentiable coordinate change sends the operations to the same operations by its tangent map.
theorem exercise_8_3_1_d {q : Point m → Point n} {T : Point m →L[ℝ] Point n} (h : HasFDerivAt q T x)
    (a b : Based x) (r : ℝ) : deriv (q ∘ a.curve) 0 = T (speed a) ∧
    T (speed a + speed b) = T (speed a) + T (speed b) ∧ T (r • speed a) = r • T (speed a) := by
  exact ⟨((show HasFDerivAt q T (a.curve 0) by rwa [a.base]).comp_hasDerivAt 0
    (a.smooth.differentiable (by simp) 0).hasDerivAt).deriv,map_add _ _ _,map_smul _ _ _⟩

def bowl (x y : ℝ) := x^2 + 4*y^2

-- 469:4-5 Graph sections are upward parabolas with common vertex at the unique minimum.
theorem exercise_8_3_2_a (x y : ℝ) : 0 ≤ bowl x y ∧ (bowl x y = 0 ↔ x = 0 ∧ y = 0) ∧
    (∀ t : ℝ, bowl (t*x) (t*y) = t^2 * bowl x y) := by
  unfold bowl; refine ⟨by positivity,⟨fun h => ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg x]⟩,
    by rintro ⟨rfl,rfl⟩; norm_num⟩,by intro; ring⟩

-- 469:6-9 Levels are empty below zero, a point at zero and ellipses of semiaxes √c and √c/2 above zero.
theorem exercise_8_3_2_b (c x y : ℝ) : bowl x y = c ↔ (c = 0 ∧ x = 0 ∧ y = 0) ∨
    (0 < c ∧ (x/Real.sqrt c)^2 + (y/(Real.sqrt c/2))^2 = 1) := by
  rcases lt_trichotomy c 0 with h|h|h
  · simp [h.ne,not_lt_of_ge h.le,ne_of_gt (h.trans_le (exercise_8_3_2_a x y).1)]
  · simp [h,(exercise_8_3_2_a x y).2.1]
  · simp only [h.ne',false_and,false_or,h,true_and,div_pow,Real.sq_sqrt h.le,bowl]
    field_simp <;> ring_nf

-- 469:10-12 Gradient (2x,8y) annihilates the tangent of every differentiable level path, including the stationary vertex.
theorem exercise_8_3_2_c {a b : ℝ → ℝ} {s t u c : ℝ} (ha : HasDerivAt a s u) (hb : HasDerivAt b t u)
    (h : ∀ᶠ z in 𝓝 u, bowl (a z) (b z) = c) : 2*a u*s + 8*b u*t = 0 := by
  have d := (ha.pow 2).add ((hb.pow 2).const_mul 4)
  have e := d.unique ((hasDerivAt_const u c).congr_of_eventuallyEq h)
  norm_num at e; linarith

-- 469:13-15 Steepest-descent proposal (2s,s⁴,bowl), s decreasing from 1 to 0; the projected velocity is parallel to the gradient, not a claim of global geodesic optimality.
theorem exercise_8_3_2_d : bowl 2 1 = 8 ∧ bowl 0 0 = 0 ∧ ∀ s : ℝ, 0 < s →
    HasDerivAt (fun t : ℝ => t^4) (8*s^4/(2*s)) s ∧
    HasDerivAt (fun t : ℝ => 2*t) (2*(2*s)/(2*s)) s := by
  refine ⟨by norm_num [bowl],by norm_num [bowl],fun s hs => ⟨?_,?_⟩⟩
  · convert! (hasDerivAt_id' s).pow 4 using 1; field_simp <;> ring
  · convert! (hasDerivAt_id' s).const_mul 2 using 1; field_simp <;> ring

-- 469:16-17 Precondition the two gradient entries by 1/2 and 1/8 to reach the minimum in one iteration.
theorem exercise_8_3_2_e (x y : ℝ) : bowl (x-(2*x)/2) (y-(8*y)/8) = 0 := by unfold bowl; ring

-- 469:18-24 A field is the gradient of its force function on the domain; physical potential uses the opposite sign.
def p469_l18 (s : Set (Point m)) (v : Point m → Point m) := ∃ U : Point m → ℝ, ∀ x ∈ s, HasGradientAt U (v x) x

private lemma planeGradient {f : Point 2 → ℝ} {x : Point 2} {D : Point 2 →L[ℝ] ℝ}
    (h : HasFDerivAt f D x) (a b : ℝ) (e : ∀ z, D z = a*z 0 + b*z 1) :
    HasGradientAt f (WithLp.toLp 2 ![a,b]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! h using 1
  ext z
  change ⟪(WithLp.toLp 2 ![a,b] : Point 2),z⟫ = D z
  simp [e,PiLp.inner_apply,Fin.sum_univ_two]; ring

-- 469:25-26 Squared radial distance gives the outward field.
theorem exercise_8_3_3_a_i (x : Point 2) : HasGradientAt (fun z : Point 2 => (z 0)^2+(z 1)^2)
    (WithLp.toLp 2 ![2*x 0,2*x 1]) x := by
  apply planeGradient (((PiLp.hasFDerivAt_apply 2 x 0).pow 2).add ((PiLp.hasFDerivAt_apply 2 x 1).pow 2))
  intro z; simp <;> ring

-- 469:26-26 Negating the potential reverses the radial arrows.
theorem exercise_8_3_3_a_ii (x : Point 2) : HasGradientAt (fun z : Point 2 => -((z 0)^2+(z 1)^2))
    (WithLp.toLp 2 ![-2*x 0,-2*x 1]) x := by
  apply planeGradient (((PiLp.hasFDerivAt_apply 2 x 0).pow 2).add ((PiLp.hasFDerivAt_apply 2 x 1).pow 2)).neg
  intro z; simp <;> ring

-- 469:27-27 On the upper half-plane the angle field rotates clockwise and decays inversely with radius.
theorem exercise_8_3_3_a_iii (x : Point 2) (h : 0 < x 1) : HasGradientAt (fun z : Point 2 => Real.arctan (z 0/z 1))
    (WithLp.toLp 2 ![x 1/((x 0)^2+(x 1)^2),-x 0/((x 0)^2+(x 1)^2)]) x := by
  have q := (theorem_8_3_2_b (s := univ) (PiLp.hasFDerivAt_apply 2 x 0).hasFDerivWithinAt
    (PiLp.hasFDerivAt_apply 2 x 1).hasFDerivWithinAt h.ne').hasFDerivAt univ_mem
  apply planeGradient ((Real.hasDerivAt_arctan _).comp_hasFDerivAt x q)
  intro z; simp; field_simp <;> ring

-- 469:27-27 Product potential exchanges coordinates in the arrow field.
theorem exercise_8_3_3_a_iv (x : Point 2) : HasGradientAt (fun z : Point 2 => z 0*z 1) (WithLp.toLp 2 ![x 1,x 0]) x := by
  apply planeGradient ((PiLp.hasFDerivAt_apply 2 x 0).mul (PiLp.hasFDerivAt_apply 2 x 1))
  intro z; simp <;> ring

-- 469:28-32 Outside the mass the force function is mass divided by radial distance, with negative radial gradient.
theorem exercise_8_3_3_b (a : ℝ) (x : Point 3) (hx : x ≠ 0) : HasGradientAt (fun y => a/‖y‖)
    ((-a/‖x‖^3) • x) x := by
  have h := norm_pos_iff.mpr hx
  have d := (Real.hasDerivAt_sqrt (show ‖x‖^2 ≠ 0 by positivity)).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] at d
  have q := ((hasDerivAt_inv h.ne').const_mul a).comp_hasFDerivAt x d
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [div_eq_mul_inv]
  convert! q using 1
  ext w; simp [real_inner_smul_left]; field_simp <;> ring

-- 469:33-42 Translate each force function and sum, excluding all source locations.
theorem exercise_8_3_3_c (a : Fin n → ℝ) (p : Fin n → Point 3) (y : Point 3) (h : ∀ i, y ≠ p i) :
    HasGradientAt (fun z => ∑ i, a i/‖z-p i‖) (∑ i, (-a i/‖y-p i‖^3) • (y-p i)) y := by
  rw [hasGradientAt_iff_hasFDerivAt,map_sum]
  apply HasFDerivAt.fun_sum
  intro i _
  simpa [Function.comp_def] using (hasGradientAt_iff_hasFDerivAt.mp
    (exercise_8_3_3_b (a i) (y-p i) (sub_ne_zero.mpr (h i)))).comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (p i))

-- 469:43-44 For outward positive charges take the negative Coulomb sum in the book convention, absorbing the unit constant.
theorem exercise_8_3_3_d (q : Fin n → ℝ) (p : Fin n → Point 3) (y : Point 3) (h : ∀ i, y ≠ p i) :
    HasGradientAt (fun z => ∑ i, -q i/‖z-p i‖) (∑ i, (q i/‖y-p i‖^3) • (y-p i)) y := by
  simpa using exercise_8_3_3_c (fun i => -q i) p y h

-- 469:45-470:8 Opposed equal-area forces divided by the slab mass converge to minus the pressure derivative over density.
theorem exercise_8_3_4_a {p : Point 3 → ℝ} {x g : Point 3} (hp : HasGradientAt p g x) (e : Point 3) (S ρ : ℝ) (hs : 0 < S) (hr : 0 < ρ) :
    Tendsto (fun h : ℝ => S*(p x-p (x+h • e))/(ρ*S*h)) (𝓝[≠] 0) (𝓝 (-⟪g,e⟫/ρ)) := by
  have t := (definition_8_3_1 e _).mp ((hasGradientAt_iff_hasFDerivAt.mp hp).hasLineDerivAt e)
  refine (t.neg.div_const ρ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have : h ≠ 0 := hh
  field_simp <;> ring

-- 470:9-11 Reassembling projected accelerations gives Euler’s pressure law.
theorem exercise_8_3_4_b (a g : Point 3) (ρ : ℝ) (hr : 0 < ρ) (h : ∀ e, ⟪a,e⟫ = -⟪g,e⟫/ρ) : ρ • a = -g := by
  apply ext_inner_right ℝ; intro e; rw [real_inner_smul_left,h,inner_neg_left]; field_simp

-- 470:12-17 Along a material streamline, velocity derivative is acceleration and pressure rate is the pressure gradient paired with velocity. Constant density gives constant head.
theorem exercise_8_3_4_c (v a g : ℝ → Point 3) (p : ℝ → ℝ) (ρ : ℝ) (hr : 0 < ρ)
    (hv : ∀ t, HasDerivAt v (a t) t) (hp : ∀ t, HasDerivAt p ⟪g t,v t⟫ t)
    (h : ∀ t, ρ • a t = -g t) (s t : ℝ) : ‖v s‖^2/2 + p s/ρ = ‖v t‖^2/2 + p t/ρ := by
  have d (u) : HasDerivAt (fun r => ‖v r‖^2/2 + p r/ρ) 0 u := by
    convert! ((hv u).norm_sq.div_const 2).add ((hp u).div_const ρ) using 1
    have e := congrArg (fun w => ⟪w,v u⟫) (h u)
    simp only [real_inner_smul_left,inner_neg_left] at e
    rw [real_inner_comm]; field_simp; linarith
  exact is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) s t

-- 470:18-24 At density two, vertical gravity one and constant pressure, the printed acceleration is not free fall.
theorem exercise_8_3_4_d_obstruction : (2:ℝ) * (-1) ≠ -1 := by norm_num

-- 470:18-24 Use pressure plus ρgz; the head gains gz along a streamline.
theorem exercise_8_3_4_d_corrected (v a G : ℝ → Point 3) (p z : ℝ → ℝ) (ρ g : ℝ) (hr : 0 < ρ)
    (hv : ∀ t, HasDerivAt v (a t) t) (hp : ∀ t, HasDerivAt (fun r => p r + ρ*g*z r) ⟪G t,v t⟫ t)
    (h : ∀ t, ρ • a t = -G t) (s t : ℝ) : ‖v s‖^2/2 + g*z s + p s/ρ = ‖v t‖^2/2 + g*z t + p t/ρ := by
  have e := exercise_8_3_4_c v a G _ ρ hr hv hp h s t
  field_simp at e ⊢; linarith

-- 470:25-26 If flow over the convex upper face is faster and heads agree at equal elevation, upper pressure is lower. Geometry alone does not specify speed.
theorem exercise_8_3_4_e (u v p q ρ : ℝ) (h : 0 ≤ v) (hs : v < u) (hr : 0 < ρ) (e : u^2/2 + p/ρ = v^2/2 + q/ρ) : p < q := by
  apply (div_lt_div_iff_of_pos_right hr).mp; nlinarith

-- 470:27-30 Full wet bottom, no overflow. Integrate annular volume divided by π; H is uniquely determined by the original depth.
theorem exercise_8_3_4_f_wet (H h g «ω» R : ℝ) (hg : 0<g) (hr : 0<R) (wet : 0≤H) :
    let u := fun r : ℝ => H+«ω»^2*r^2/(2*g)
    (∀ r, 0≤u r ∧ HasDerivAt u («ω»^2*r/g) r) ∧
    ((∫ r in (0:ℝ)..R, 2*r*u r) = R^2*h ↔ H=h-«ω»^2*R^2/(4*g)) := by
  intro u
  have d (r : ℝ) : HasDerivAt (fun t : ℝ => H*t^2+«ω»^2*t^4/(4*g)) (2*r*u r) r := by
    convert! (((hasDerivAt_id' r).pow 2).const_mul H).add ((((hasDerivAt_id' r).pow 4).const_mul («ω»^2)).div_const (4*g)) using 1
    unfold u;field_simp;ring
  constructor
  · intro r;refine ⟨by unfold u; positivity,?_⟩
    convert! ((((hasDerivAt_id' r).pow 2).const_mul («ω»^2)).div_const (2*g)).const_add H using 1
    field_simp;ring
  have c : Continuous (fun r => 2*r*u r) := by unfold u;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r) (c.intervalIntegrable _ _)]
  simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,zero_div,add_zero,sub_zero]
  rw [show H*R^2+«ω»^2*R^4/(4*g)=R^2*(H+«ω»^2*R^2/(4*g)) by ring,mul_right_inj' (pow_ne_zero 2 hr.ne')]
  constructor <;> intro <;> linarith

-- 470:31-34 Hydrostatic pressure over the parabolic surface with vertex H has radial and vertical derivatives giving centripetal acceleration under the corrected law.
theorem exercise_8_3_4_g (H g ρ «ω» r z p₀ : ℝ) (hg : 0 < g) :
    HasDerivAt (fun s => p₀ + ρ*g*(H+«ω»^2*s^2/(2*g)-z)) (ρ*«ω»^2*r) r ∧
    HasDerivAt (fun t => p₀ + ρ*g*(H+«ω»^2*r^2/(2*g)-t)) (-ρ*g) z := by
  constructor
  · convert! (((((((hasDerivAt_id' r).pow 2).const_mul («ω»^2)).div_const (2*g)).const_add H).sub_const z).const_mul (ρ*g)).const_add p₀ using 1
    field_simp <;> ring
  · convert! ((((hasDerivAt_id' z).const_sub (H+«ω»^2*r^2/(2*g))).const_mul (ρ*g)).const_add p₀) using 1; ring

-- 470:27-30 Tangential pressure balance on the wetted annulus, including the case of a wet axis.
theorem exercise_8_3_4_f_profile (U : ℝ → ℝ) (A R ρ g «ω» : ℝ) (hr : 0<ρ) (hg : 0<g)
    (c : ContinuousOn U (Icc A R)) (d : ∀ r ∈ Ioo A R, ∃ v, HasDerivAt U v r ∧ ρ*«ω»^2*r-ρ*g*v=0) :
    ∀ r ∈ Icc A R, U r=U A+«ω»^2*(r^2-A^2)/(2*g) := by
  intro r t
  rcases t.1.eq_or_lt with e|a
  · rw [e];ring
  let Q := fun u => U u-«ω»^2*u^2/(2*g)
  have b : ContinuousOn Q (Icc A r) := (c.mono (Icc_subset_Icc_right t.2)).sub (by fun_prop)
  have k (u) (hu : u∈Ioo A r) : HasDerivAt Q 0 u := by
    obtain ⟨v,w,e⟩ := d u ⟨hu.1,hu.2.trans_le t.2⟩
    have l := (mul_eq_zero.mp (show ρ*(«ω»^2*u-g*v)=0 by linear_combination e)).resolve_left hr.ne'
    convert! w.sub ((((hasDerivAt_id' u).pow 2).const_mul («ω»^2)).div_const (2*g)) using 1
    field_simp; norm_num; linarith
  obtain ⟨u,_,e⟩ := exists_hasDerivAt_eq_slope Q (fun _ => 0) a b k
  have l : Q r-Q A=0 := (div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr a.ne')
  unfold Q at l;linear_combination l

-- 470:27-30 With a dry disk of radius A, integrate only over the positive-height annulus.
theorem exercise_8_3_4_f_dry (R A q h : ℝ) (p : 0<q) (u : 0≤A) (a : A≤R) (hp : 0≤h) :
    (∀ r ∈ Icc (0:ℝ) R, max 0 (q*(r^2-A^2))=0 ↔ r≤A) ∧
    ((∫ r in A..R, 2*r*(q*(r^2-A^2)))=R^2*h ↔ A^2=R^2-√(2*R^2*h/q)) := by
  constructor
  · intro r hr;constructor
    · intro e
      have l := (le_max_right (0:ℝ) (q*(r^2-A^2))).trans e.le
      by_contra! t
      exact (not_lt.mpr l) (mul_pos p (sub_pos.mpr (by nlinarith)))
    · intro e;exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr (pow_le_pow_left₀ hr.1 e _)))
  have d (r : ℝ) : HasDerivAt (fun x => q*(x^2-A^2)^2/2) (2*r*(q*(r^2-A^2))) r := by
    convert! (((((hasDerivAt_id' r).pow 2).sub_const (A^2)).pow 2).const_mul q).div_const 2 using 1; simp [Pi.pow_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r) ((show Continuous (fun r => 2*r*(q*(r^2-A^2))) by fun_prop).intervalIntegrable _ _)]
  have b := sub_nonneg.mpr (pow_le_pow_left₀ u a 2)
  constructor
  · intro e
    have z : 2*R^2*h/q=(R^2-A^2)^2 := by rw [div_eq_iff p.ne'];linear_combination -2*e
    rw [z,Real.sqrt_sq b];ring
  · intro e
    have z : R^2-A^2=√(2*R^2*h/q) := by linarith
    rw [z,Real.sq_sqrt (by positivity)];field_simp;ring

-- 470:31-34 The vertical component of the unweighted potential is nonzero at density two.
theorem exercise_8_3_4_g_printed_obstruction (z : ℝ) :
    HasDerivAt (fun u => u+2*(1-u)) (-1) z ∧ (2:ℝ)*0 ≠ -(-1) := by
  exact ⟨by convert! (hasDerivAt_id' z).add (((hasDerivAt_id' z).const_sub 1).const_mul 2) using 1;norm_num,by norm_num⟩

-- 470:35-37 Rigid rotation alone moves neither a passive tracer's radius nor its height.
theorem exercise_8_3_4_h_tracer (x y z : ℝ → ℝ) («ω» : ℝ)
    (d : ∀ t, HasDerivAt x (-«ω»*y t) t ∧ HasDerivAt y («ω»*x t) t ∧ HasDerivAt z 0 t) (s t : ℝ) :
    x s^2+y s^2=x t^2+y t^2 ∧ z s=z t := by
  have k (u) : HasDerivAt (fun u => x u^2+y u^2) 0 u := by
    convert! ((d u).1.pow 2).add ((d u).2.1.pow 2) using 1;ring
  exact ⟨is_const_of_deriv_eq_zero (fun u => (k u).differentiableAt) (fun u => (k u).deriv) s t,
    is_const_of_deriv_eq_zero (fun u => (d u).2.2.differentiableAt) (fun u => (d u).2.2.deriv) s t⟩

abbrev FreeSurfaceBalance := @exercise_8_3_4_f_profile
abbrev DryCoreRadius := @exercise_8_3_4_f_dry
abbrev PressureVerticalMismatch := @exercise_8_3_4_g_printed_obstruction
abbrev RigidTracer := @exercise_8_3_4_h_tracer
abbrev RotatingLiquidVolume := @exercise_8_3_4_f_wet
abbrev PathEquivalence := @exercise_8_3_1_a
abbrev VelocityClasses := @exercise_8_3_1_b
abbrev PathArithmetic := @exercise_8_3_1_c
abbrev ChartIndependentVelocity := @exercise_8_3_1_d
abbrev EllipticParaboloid := @exercise_8_3_2_a
abbrev EllipseLevels := @exercise_8_3_2_b
abbrev NormalToEllipse := @exercise_8_3_2_c
abbrev DescentTrace := @exercise_8_3_2_d
abbrev DiagonalGradientStep := @exercise_8_3_2_e
abbrev PotentialField := @p469_l18
abbrev OutgoingField := @exercise_8_3_3_a_i
abbrev IngoingField := @exercise_8_3_3_a_ii
abbrev AngularField := @exercise_8_3_3_a_iii
abbrev SaddleField := @exercise_8_3_3_a_iv
abbrev PointPotential := @exercise_8_3_3_b
abbrev SuperposedMasses := @exercise_8_3_3_c
abbrev ElectricForceFunction := @exercise_8_3_3_d
abbrev FacePressure := @exercise_8_3_4_a
abbrev EulerConsistency := @exercise_8_3_4_b
abbrev BernoulliAlongFlow := @exercise_8_3_4_c
abbrev GravityUnits := @exercise_8_3_4_d_obstruction
abbrev GravityHead := @exercise_8_3_4_d_corrected
abbrev PressureLift := @exercise_8_3_4_e
abbrev RotatingPressure := @exercise_8_3_4_g

end
end Zorich.MathematicalAnalysis1.Chapter08
