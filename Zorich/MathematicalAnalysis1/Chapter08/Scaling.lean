import Zorich.MathematicalAnalysis1.Chapter08.Fields
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics
variable {m n k : ℕ} {x : Point m}

-- 470:38-45 The relative increment minus the sum of relative input errors is little-o of the perturbation.
theorem exercise_8_3_5_a (hx : ∀ i, x i ≠ 0) : (fun h : Point m =>
    ((∏ i, (x+h) i) - ∏ i, x i)/(∏ i, x i) - ∑ i, h i/x i) =o[𝓝 0] (fun h => h) := by
  have d := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i)
  have r := (hasFDerivAt_iff_isLittleO_nhds_zero.mp d).const_mul_left (∏ i, x i)⁻¹
  refine r.congr_left (fun h => ?_)
  rw [mul_sub,← div_eq_inv_mul,ContinuousLinearMap.sum_apply,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  have e := Finset.prod_erase_mul _ (fun i => x i) (Finset.mem_univ i)
  have ne := (Finset.prod_ne_zero_iff (s := Finset.univ.erase i)).mpr (fun j _ => hx j)
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,PiLp.proj_apply,← e]
  field_simp [hx i]

-- 471:4-12 A constant numerator and denominator t at one give relative derivative −1 rather than 1.
theorem exercise_8_3_5_b_obstruction : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 ∧ (-1 : ℝ) ≠ 1 := by
  exact ⟨by simpa using hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0),by norm_num⟩

-- 471:4-12 Take logarithms of absolute values of nonvanishing factors; add numerator log differentials and subtract denominator ones. Empty denominator recovers the product.
theorem exercise_8_3_5_b_corrected (f : Fin n → Point m → ℝ) (g : Fin k → Point m → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (h : ∀ i, f i x ≠ 0) (j : ∀ i, g i x ≠ 0) :
    HasFDerivAt (fun y => Real.log ((∏ i, f i y)/(∏ i, g i y)))
      ((∑ i, (f i x)⁻¹ • fderiv ℝ (f i) x) - ∑ i, (g i x)⁻¹ • fderiv ℝ (g i) x) x := by
  have d := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf i).hasFDerivAt.log (h i))).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hg i).hasFDerivAt.log (j i)))
  apply d.congr_of_eventuallyEq
  filter_upwards [eventually_all.mpr (fun i => (hf i).continuousAt.eventually_ne (h i)),
    eventually_all.mpr (fun i => (hg i).continuousAt.eventually_ne (j i))] with y hy zy
  simp only [Real.log_div (Finset.prod_ne_zero_iff.mpr (fun i _ => hy i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => zy i)),Real.log_prod (fun i _ => hy i),Real.log_prod (fun i _ => zy i)]
  rfl

-- 471:13-20 Homogeneity with an explicit weight (λⁿ or abs(λ)ⁿ) only when both endpoints are admissible.
def p471_l13 (G : Set (Point m)) (f : Point m → ℝ) (w : ℝ → ℝ) :=
  ∀ x ∈ G, ∀ t : ℝ, t • x ∈ G → f (t • x) = w t * f x

-- 471:21-22 Local homogeneity is the full two-point law on some neighborhood at each point.
def p471_l21 (G : Set (Point m)) (f : Point m → ℝ) (w : ℝ → ℝ) :=
  ∀ x ∈ G, ∃ U ∈ 𝓝 x, U ⊆ G ∧ p471_l13 U f w

-- 471:23-24 Only multiplicativity and nonvanishing at positive scales are needed, not regularity of f.
theorem exercise_8_3_6_a {G : Set (Point m)} {f : Point m → ℝ} {w : ℝ → ℝ}
    (o : IsOpen G) (c : Convex ℝ G) (h : p471_l21 G f w) (one : w 1 = 1)
    (mul : ∀ s t, w (s*t) = w s*w t) (nz : ∀ s, 0 < s → w s ≠ 0) : p471_l13 G f w := by
  have pos (u : Point m) (hu : u ∈ G) (r : ℝ) (hr : 0 < r) (k : r • u ∈ G) : f (r • u) = w r*f u := by
    let I := {t : ℝ | t • u ∈ G} ∩ Ioi 0
    have io : IsOpen I := (o.preimage (show Continuous (fun t : ℝ => t • u) by fun_prop)).inter isOpen_Ioi
    have ic : Convex ℝ I := by
      apply Convex.inter _ (convex_Ioi _)
      intro a ha b hb s t hs ht st
      change (s*a+t*b) • u ∈ G
      rw [add_smul,← smul_smul,← smul_smul]; exact c ha hb hs ht st
    let q := fun t : ℝ => f (t • u)/w t
    have d (t) (ht : t ∈ I) : HasDerivAt q 0 t := by
      obtain ⟨U,hn,_,hU⟩ := h _ ht.1
      have v : 0 < t := ht.2
      have cont : Continuous (fun b : ℝ => b • u) := by fun_prop
      apply (hasDerivAt_const t (q t)).congr_of_eventuallyEq
      filter_upwards [cont.continuousAt.preimage_mem_nhds hn,lt_mem_nhds v] with b hb bp
      have e := hU _ (mem_of_mem_nhds hn) (b/t) (by rw [smul_smul,div_mul_cancel₀ _ v.ne']; exact hb : (b/t) • (t • u) ∈ U)
      rw [smul_smul,div_mul_cancel₀ _ v.ne'] at e
      have ew := mul (b/t) t
      rw [div_mul_cancel₀ _ v.ne'] at ew
      change f (b • u)/w b = f (t • u)/w t
      rw [div_eq_div_iff (nz _ bp) (nz _ v),e,ew]; ring
    have k' := io.is_const_of_deriv_eq_zero ic.isPreconnected (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (d t ht).deriv) (show r ∈ I from ⟨k,hr⟩) (show 1 ∈ I from ⟨by simpa using hu,by simp⟩)
    simpa [q,one,div_eq_iff (nz _ hr),mul_comm] using k'
  intro u hu r k
  by_cases hr : 0 < r
  · exact pos u hu r hr k
  have zero : (0 : Point m) ∈ G := by
    have a : 0<1-r := by linarith
    have e := c hu k (show 0 ≤ -r/(1-r) by exact div_nonneg (by linarith) a.le)
      (show 0 ≤ 1/(1-r) by positivity) (by field_simp <;> ring)
    rw [smul_smul,← add_smul,show -r/(1-r)+1/(1-r)*r=0 by field_simp <;> ring,zero_smul] at e
    exact e
  obtain ⟨U,hn,j,hU⟩ := h 0 zero
  have near (v : Point m) : ∀ᶠ b : ℝ in 𝓝[>] 0, b • v ∈ U := by
    have l : Tendsto (fun b : ℝ => b • v) (𝓝 0) (𝓝 0) := by simpa using (show Continuous (fun b : ℝ => b • v) by fun_prop).tendsto (0:ℝ)
    exact (l.mono_left nhdsWithin_le_nhds) hn
  obtain ⟨b,bp,b1,b2⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and ((near u).and (near (r • u)))).exists
  have e := hU _ b1 r (by rw [smul_comm]; exact b2 : r • (b • u) ∈ U)
  rw [smul_comm r b,pos _ k b bp (j b2),pos _ hu b bp (j b1),mul_left_comm (w r) (w b)] at e
  exact mul_left_cancel₀ (nz _ bp) e

def slitRegion := {z : Point 2 | z 0 ≠ 2 ∨ z 1 < 0}
def slitValue (z : Point 2) := if 2 < z 0 ∧ 0 < z 1 then (z 1)^4/z 0 else (z 1)^3

-- 471:25-33 On the right half-plane an admissible dilation between two points must have positive sign.
theorem exercise_8_3_6_b : p471_l21 slitRegion slitValue (fun t => t^3) := by
  intro z hz
  have aux (U : Set (Point 2)) (h : U ∈ 𝓝 z) (j : ∀ y ∈ U, y 0 < 2 ∨ y 1 < 0) :
      ∃ U ∈ 𝓝 z, U ⊆ slitRegion ∧ p471_l13 U slitValue (fun t => t^3) := by
    have k (y) (hy : y ∈ U) : slitValue y = (y 1)^3 := if_neg (by rcases j y hy with l|l <;> intro e <;> linarith [e.1,e.2])
    refine ⟨U,h,fun y hy => (j y hy).imp_left ne_of_lt,?_⟩
    intro y hy t ht; rw [k y hy,k _ ht];exact mul_pow t (y 1) 3
  have c (i : Fin 2) : Continuous (fun z : Point 2 => z i) := by fun_prop
  rcases hz with h|h
  · rcases h.lt_or_gt with l|l
    · exact aux {y | y 0 < 2} ((c 0).continuousAt.preimage_mem_nhds (gt_mem_nhds l)) (fun _ hy => .inl hy)
    refine ⟨{y | 2 < y 0},(c 0).continuousAt.preimage_mem_nhds (lt_mem_nhds l),fun y hy => .inl (ne_of_gt hy),?_⟩
    intro y hy t ht
    change 2 < y 0 at hy
    change 2 < t*y 0 at ht
    have hp : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*y 0) (by linarith)
    have h0 : 0 < y 0 := by linarith
    change (if 2 < t*y 0 ∧ 0 < t*y 1 then (t*y 1)^4/(t*y 0) else (t*y 1)^3) = t^3 * slitValue y
    by_cases b : 0 < y 1
    · rw [if_pos ⟨ht,mul_pos hp b⟩,slitValue,if_pos ⟨hy,b⟩];field_simp <;> ring
    have e := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt b)
    simp [slitValue,b,not_lt.mpr e,mul_pow]
  exact aux {y | y 1 < 0} ((c 1).continuousAt.preimage_mem_nhds (gt_mem_nhds h)) (fun _ hy => .inr hy)

-- 471:25-33 Dilation from (1,2) to (3,6) changes the cubic ratio.
theorem p471_l25 : ¬ p471_l13 slitRegion slitValue (fun t => t^3) := by
  let u : Point 2 := WithLp.toLp 2 ![1,2]
  intro k
  have e := k u (by norm_num [slitRegion,u]) 3 (by norm_num [slitRegion,u])
  norm_num [slitValue,u] at e

-- 471:34-39 Adjacent products have degree two; parameter m+1 includes the empty sum.
theorem exercise_8_3_6_c_i (x : Point (m+1)) (t : ℝ) :
    (∑ i : Fin m, (t*x i.castSucc)*(t*x i.succ)) = t^2 * ∑ i : Fin m, x i.castSucc*x i.succ := by
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

-- 471:40-45 A quadratic over a cubic has degree minus one wherever both denominators are nonzero.
theorem exercise_8_3_6_c_ii (a b c d t : ℝ) (h : a*b*c+b*c*d ≠ 0) (ht : t ≠ 0) :
    ((t*a)*(t*b)+(t*c)*(t*d))/((t*a)*(t*b)*(t*c)+(t*b)*(t*c)*(t*d)) =
      t⁻¹*((a*b+c*d)/(a*b*c+b*c*d)) := by
  rw [show t*a*(t*b)*(t*c)+t*b*(t*c)*(t*d) = t^3*(a*b*c+b*c*d) by ring]; field_simp <;> ring

-- 471:46-50 Absolute product raised to real ℓ has absolute scaling degree mℓ on its natural domain.
theorem exercise_8_3_6_c_iii (x : Point m) (t l : ℝ) : |∏ i, t*x i| ^ l = |t| ^ ((m:ℝ)*l) * |∏ i, x i| ^ l := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,abs_mul,abs_pow,
    Real.mul_rpow (by positivity) (by positivity),Real.rpow_natCast_mul (abs_nonneg t)]

-- 471:51-65 Differentiate the scaling identity at one; the weight derivative is the degree (including signed powers differentiable at one).
theorem exercise_8_3_6_d {G : Set (Point m)} {f : Point m → ℝ} {w : ℝ → ℝ} {d : ℝ} (hw : HasDerivAt w d 1)
    (hl : p471_l21 G f w) (hx : x ∈ G) (hf : DifferentiableAt ℝ f x) :
    (∑ i, x i * definition_8_2_2 f x i) = d*f x := by
  obtain ⟨U,hU,_,hu⟩ := hl x hx
  have t : HasDerivAt (fun r : ℝ => r • x) x 1 := by simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have a := (show HasFDerivAt f (fderiv ℝ f x) ((1:ℝ) • x) by simpa using hf.hasFDerivAt).comp_hasDerivAt 1 t
  have e : ∀ᶠ r : ℝ in 𝓝 1, f (r • x) = w r * f x := by
    filter_upwards [t.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 ((1:ℝ) • x) by simpa)] with r hr
    exact hu x (mem_of_mem_nhds hU) r hr
  have q := a.unique ((hw.mul_const (f x)).congr_of_eventuallyEq e)
  rw [(proposition_8_2_2 (s := univ) univ_mem hf.hasFDerivAt.hasFDerivWithinAt).2] at q
  simpa [mul_comm] using q

-- 471:66-67 The C¹ function x abs(x) has Euler degree two but changes sign under reflection on every neighborhood of zero.
theorem exercise_8_3_6_e_obstruction : let f := fun t : ℝ => t*|t|
    (∀ t, HasDerivAt f (2*|t|) t ∧ t*(2*|t|) = 2*f t) ∧
      (∀ t : ℝ, 0 < t → f (-t) ≠ (-1:ℝ)^2*f t) := by
  dsimp
  constructor
  · intro t
    refine ⟨?_,by ring⟩
    rcases lt_trichotomy t 0 with h|rfl|h
    · rw [abs_of_neg h]; convert! ((hasDerivAt_id' t).mul (hasDerivAt_id' t).neg).congr_of_eventuallyEq
        (show (fun z : ℝ => z*|z|) =ᶠ[𝓝 t] fun z => z*(-z) by
          filter_upwards [gt_mem_nhds h] with z hz; rw [abs_of_neg hz]) using 1; simp only [Pi.neg_apply]; ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]; simpa using (continuous_abs.tendsto (0:ℝ)).mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds) |>.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht; simp [show t ≠ 0 from ht])
    · rw [abs_of_pos h]; convert! ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq
        (show (fun z : ℝ => z*|z|) =ᶠ[𝓝 t] fun z => z*z by
          filter_upwards [lt_mem_nhds h] with z hz; rw [abs_of_pos hz]) using 1; ring
  · intro t h; rw [abs_neg,abs_of_pos h]; nlinarith

-- 471:68-69 On a positive open interval where the ray stays in the domain, the Euler identity makes t⁻ᵈ f(tx) constant.
theorem hint_8_3_6_e (f : Point m → ℝ) (d : ℝ) (x : Point m) (I : Set ℝ) (ho : IsOpen I) (hc : IsPreconnected I)
    (hp : I ⊆ Ioi 0) (hf : ∀ r ∈ I, DifferentiableAt ℝ f (r • x))
    (h : ∀ r ∈ I, fderiv ℝ f (r • x) (r • x) = d*f (r • x)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    s^(-d)*f (s • x) = t^(-d)*f (t • x) := by
  have z (r) (hr : r ∈ I) : HasDerivAt (fun a : ℝ => a^(-d)*f (a • x)) 0 r := by
    have pos : 0 < r := hp hr
    have e := h r hr
    rw [map_smul,smul_eq_mul] at e
    have u := (hf r hr).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).smul_const x)
    convert! ((hasDerivAt_id' r).rpow_const (p := -d) (Or.inl pos.ne')).mul u using 1
    simp [Real.rpow_sub_one pos.ne']; field_simp; linear_combination -(r^(-d))*e
  exact ho.is_const_of_deriv_eq_zero hc (fun r hr => (z r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (z r hr).deriv) hs ht

-- 471:66-69 On a convex open neighborhood Euler gives the two-point power law for all positive dilations.
theorem exercise_8_3_6_e_corrected {G : Set (Point m)} (o : IsOpen G) (c : Convex ℝ G) (f : Point m → ℝ) (d : ℝ)
    (h : ∀ y ∈ G, DifferentiableAt ℝ f y) (e : ∀ y ∈ G, fderiv ℝ f y y = d*f y)
    (x : Point m) (hx : x ∈ G) (r : ℝ) (hr : 0<r) (k : r • x ∈ G) : f (r • x) = r^d * f x := by
  let I := {t : ℝ | t • x ∈ G} ∩ Ioi 0
  have io : IsOpen I := (o.preimage (show Continuous (fun t : ℝ => t • x) by fun_prop)).inter isOpen_Ioi
  have ic : Convex ℝ I := by
    apply Convex.inter _ (convex_Ioi _)
    intro a ha b hb s t hs ht st
    change (s*a+t*b) • x ∈ G
    rw [add_smul,← smul_smul,← smul_smul];exact c ha hb hs ht st
  have eq := hint_8_3_6_e f d x I io ic.isPreconnected (fun _ t => t.2)
    (fun _ t => h _ t.1) (fun _ t => e _ t.1) (show r ∈ I from ⟨k,hr⟩) (show 1 ∈ I from ⟨by simpa using hx,by simp⟩)
  simpa [Real.rpow_neg hr.le,inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hr d).ne'] using eq

-- 472:4-23 Length, mass and time exponents give dimensions of velocity, acceleration and force by division by time and multiplication by mass.
theorem exercise_8_3_7_units (L M T : ℝ) (h : 0 < T) : L/T = L*T⁻¹ ∧ (L/T)/T = L/T^2 ∧ M*((L/T)/T) = M*L/T^2 := by
  refine ⟨div_eq_mul_inv _ _,?_,?_⟩ <;> field_simp <;> ring

-- 472:24-38 Changing length units by a positive multiplier rescales the hypotenuse by the same factor.
theorem exercise_8_3_7_triangle (a b t : ℝ) (ht : 0 < t) : Real.sqrt ((t*a)^2+(t*b)^2) = t*Real.sqrt (a^2+b^2) := by
  rw [show (t*a)^2+(t*b)^2 = t^2*(a^2+b^2) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

-- 472:39-45 For the first projection the scale multiplier is the first scale and identity scaling distinguishes inputs 1 and 2.
theorem p472_l39_obstruction : (∀ a b c x y z : ℝ, (fun s t u : ℝ => s) (a*x) (b*y) (c*z) = a*x) ∧ (1:ℝ) ≠ 2 :=
  ⟨by intros; rfl,by norm_num⟩

-- 472:39-473:8 Use all three original arguments and the scale triple as multiplier input.
def p472_l39_corrected (f φ : ℝ → ℝ → ℝ → ℝ) := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
  ∀ x y z : ℝ, f (a*x) (b*y) (c*z) = φ a b c * f x y z

-- 473:9-11 Both functions zero satisfy covariance but no real power vanishes at one.
theorem exercise_8_3_7_a_obstruction : Differentiable ℝ (fun _ : ℝ => (0:ℝ)) ∧ (∀ a x : ℝ, 0 = (0:ℝ)*0) ∧
    ¬ ∃ d : ℝ, ∀ a : ℝ, 0 < a → (0:ℝ) = a^d := by
  refine ⟨differentiable_const _,by simp,?_⟩; rintro ⟨d,h⟩; simpa using h 1 one_pos

-- 473:9-11 For a nonzero response and differentiable multiplier, the character on positive scales is a power of exponent φ′(1).
theorem exercise_8_3_7_a_corrected (f φ : ℝ → ℝ) (x : ℝ) (hx : f x ≠ 0) (hd : Differentiable ℝ φ)
    (h : ∀ a : ℝ, 0 < a → ∀ y, f (a*y) = φ a*f y) (a : ℝ) (ha : 0 < a) : φ a = a^(deriv φ 1) := by
  have one : φ 1 = 1 := mul_right_cancel₀ hx (by simpa using (h 1 one_pos x).symm)
  let d := deriv φ 1
  have z (r : ℝ) (hr : 0 < r) : HasDerivAt (fun t : ℝ => φ t/t^d) 0 r := by
    have eq : (fun t => φ (t*r)) =ᶠ[𝓝 1] (fun t => φ t * φ r) := by
      filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
      apply mul_right_cancel₀ hx
      rw [← h _ (mul_pos ht hr),mul_assoc,h _ ht,h _ hr,mul_assoc]
    have e := ((hd _).hasDerivAt.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const r)).unique
      (((hd 1).hasDerivAt.mul_const (φ r)).congr_of_eventuallyEq eq)
    simp only [one_mul] at e
    convert! (hd r).hasDerivAt.div ((hasDerivAt_id' r).rpow_const (p := d) (Or.inl hr.ne'))
      (Real.rpow_pos_of_pos hr _).ne' using 1
    simp [Real.rpow_sub_one hr.ne',d]; field_simp; linear_combination -e
  have q := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr => (z r hr).differentiableAt.differentiableWithinAt) (fun r hr => (z r hr).deriv) ha (show (1:ℝ) ∈ Ioi 0 by simp)
  simpa [one,div_eq_iff (Real.rpow_pos_of_pos ha d).ne',d] using q

-- 473:12-19 Split a scaling into its three commuting axial factors, testing each on a nonzero response.
theorem exercise_8_3_7_b_corrected (f φ : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) (k : f x y z ≠ 0)
    (h : p472_l39_corrected f φ) (dx : Differentiable ℝ (fun r => φ r 1 1))
    (dy : Differentiable ℝ (fun r => φ 1 r 1)) (dz : Differentiable ℝ (fun r => φ 1 1 r)) :
    ∃ d e g : ℝ, ∀ a b c : ℝ, 0<a → 0<b → 0<c → φ a b c = a^d*b^e*c^g := by
  refine ⟨deriv (fun r => φ r 1 1) 1,deriv (fun r => φ 1 r 1) 1,deriv (fun r => φ 1 1 r) 1,?_⟩
  intro a b c ha hb hc
  have u := exercise_8_3_7_a_corrected (fun r => f r y z) _ x k dx
    (fun t ht r => by simpa using h t 1 1 ht one_pos one_pos r y z) a ha
  have v := exercise_8_3_7_a_corrected (fun r => f x r z) _ y k dy
    (fun t ht r => by simpa using h 1 t 1 one_pos ht one_pos x r z) b hb
  have w := exercise_8_3_7_a_corrected (fun r => f x y r) _ z k dz
    (fun t ht r => by simpa using h 1 1 t one_pos one_pos ht x y r) c hc
  apply mul_right_cancel₀ k
  rw [← h a b c ha hb hc,← u,← v,← w]
  have r := h a 1 1 ha (show (1:ℝ) ∈ Ioi 0 by simp) one_pos x (b*y) (c*z)
  have s := h 1 b 1 one_pos hb one_pos x y (c*z)
  have t := h 1 1 c one_pos one_pos hc x y z
  simp only [one_mul] at r s t
  rw [r,s,t];ring

-- 473:20-24 A zero exponent means invariance under all positive rescalings of that unit.
theorem exercise_8_3_7_c (d : ℝ) : (∀ a : ℝ, 0 < a → a^d = 1) ↔ d = 0 := by
  constructor
  · intro h; exact (Real.rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num)).mp (by simp [h 2 (by norm_num)])
  · rintro rfl; simp

def weight (p x : Fin k → ℝ) := ∏ i, x i ^ p i

-- 473:25-71 Apply unit covariance with derived scale factors given by dimension monomials, separating k independent inputs from n remaining inputs.
theorem exercise_8_3_7_d (f : (Fin k → ℝ) → (Fin n → ℝ) → ℝ) (p : Fin k → ℝ) (q : Fin n → Fin k → ℝ)
    (x : Fin k → ℝ) (y : Fin n → ℝ) (z : ℝ) (hz : z = f x y)
    (law : ∀ a : Fin k → ℝ, (∀ i, 0 < a i) → ∀ b : Fin n → ℝ, (∀ i, b i = weight (q i) a) →
      f (a*x) (b*y) = weight p a * f x y) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    weight p a * z = f (a*x) (fun i => weight (q i) a * y i) := by
  rw [hz]; exact (law a ha _ (fun _ => rfl)).symm

-- 473:72-474:7 Normalize positive independent inputs to one, leaving only the dimensionless arguments of the Π-theorem.
theorem exercise_8_3_7_e (f : (Fin k → ℝ) → (Fin n → ℝ) → ℝ) (p : Fin k → ℝ) (q : Fin n → Fin k → ℝ)
    (x : Fin k → ℝ) (y : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (law : ∀ a : Fin k → ℝ, (∀ i, 0 < a i) → weight p a * f x y = f (a*x) (fun i => weight (q i) a * y i)) :
    f x y / weight p x = f 1 (fun i => y i / weight (q i) x) := by
  have r (u : Fin k → ℝ) : weight u x⁻¹ = (weight u x)⁻¹ := by
    simp [weight,Real.inv_rpow (hx _).le]
  have e : x⁻¹*x = 1 := by ext i; simp [(hx i).ne']
  simpa only [r,e,div_eq_inv_mul] using law x⁻¹ (fun i => inv_pos.mpr (hx i))

-- 474:8-9 With no remaining variables only the numerical factor f(1) is undetermined.
theorem exercise_8_3_7_f (u c w : ℝ) (hw : w ≠ 0) (h : u/w = c) : u = c*w := (div_eq_iff hw).mp h

-- 474:9-12 Normalize length and gravitational acceleration by changing length and time units; the angle stays fixed and mass scales independently.
theorem exercise_8_3_7_f_pendulum (P : ℝ → ℝ → ℝ → ℝ → ℝ) (l g m θ : ℝ) (hl : 0<l) (hg : 0<g) (hm : 0<m)
    (h : ∀ a b c : ℝ, 0<a → 0<b → 0<c → P (a*l) (a*g/c^2) (b*m) θ = c*P l g m θ) :
    P l g m θ = P 1 1 1 θ * Real.sqrt (l/g) := by
  have e := h l⁻¹ m⁻¹ (Real.sqrt (g/l)) (by positivity) (by positivity) (by positivity)
  rw [Real.sq_sqrt (by positivity),inv_mul_cancel₀ hl.ne',inv_mul_cancel₀ hm.ne',show l⁻¹*g/(g/l)=1 by field_simp] at e
  rw [e,mul_right_comm,← Real.sqrt_mul (by positivity),show g/l*(l/g)=1 by field_simp,Real.sqrt_one,one_mul]

-- 474:13-14 Force has dimension ML/T²; normalize m,r,F to obtain period proportional to √(mr/F).
theorem exercise_8_3_7_g (P : ℝ → ℝ → ℝ → ℝ) (m r F : ℝ) (hm : 0<m) (hr : 0<r) (hF : 0<F)
    (h : ∀ a b c : ℝ, 0<a → 0<b → 0<c → P (a*m) (b*r) (a*b*F/c^2) = c*P m r F) :
    P m r F = P 1 1 1 * Real.sqrt (m*r/F) := by
  have e := h m⁻¹ r⁻¹ (Real.sqrt (F/(m*r))) (by positivity) (by positivity) (by positivity)
  rw [Real.sq_sqrt (by positivity),inv_mul_cancel₀ hr.ne',inv_mul_cancel₀ hm.ne',show m⁻¹*r⁻¹*F/(F/(m*r))=1 by field_simp] at e
  rw [e,mul_right_comm,← Real.sqrt_mul (by positivity),show F/(m*r)*(m*r/F)=1 by field_simp,Real.sqrt_one,one_mul]

-- 474:15-19 Cancel the common constants in squared period ratios; a distinct positive radius ratio forces inverse square force.
theorem exercise_8_3_7_h (r α : ℝ) (hr : 0<r) (hne : r ≠ 1) (e : r*r^α = r^3) : α = 2 := by
  apply (Real.rpow_right_inj hr hne).mp
  rw [Real.rpow_two]; apply mul_left_cancel₀ hr.ne'; rw [e]; ring

abbrev ProductRelativeError := @exercise_8_3_5_a
abbrev ReciprocalErrorSign := @exercise_8_3_5_b_obstruction
abbrev LogarithmicErrors := @exercise_8_3_5_b_corrected
abbrev ScalingLaw := @p471_l13
abbrev LocalScaling := @p471_l21
abbrev ConvexScalingExtension := @exercise_8_3_6_a
abbrev SlitScalingGerms := @exercise_8_3_6_b
abbrev SlitScalingFailure := @p471_l25
abbrev NeighborQuadratic := @exercise_8_3_6_c_i
abbrev RationalDegree := @exercise_8_3_6_c_ii
abbrev AbsoluteProductDegree := @exercise_8_3_6_c_iii
abbrev EulerHomogeneity := @exercise_8_3_6_d
abbrev SignedEulerFailure := @exercise_8_3_6_e_obstruction
abbrev ConstantRayRatio := @hint_8_3_6_e
abbrev PositiveEulerScaling := @exercise_8_3_6_e_corrected
abbrev MechanicalUnits := @exercise_8_3_7_units
abbrev HypotenuseCovariance := @exercise_8_3_7_triangle
abbrev RepeatedInputFailure := @p472_l39_obstruction
abbrev DimensionFunction := @p472_l39_corrected
abbrev ZeroResponse := @exercise_8_3_7_a_obstruction
abbrev ScaleCharacter := @exercise_8_3_7_a_corrected
abbrev ThreeScaleCharacter := @exercise_8_3_7_b_corrected
abbrev DimensionlessAxis := @exercise_8_3_7_c
abbrev DimensionCovariance := @exercise_8_3_7_d
abbrev PiReduction := @exercise_8_3_7_e
abbrev IndependentDimensions := @exercise_8_3_7_f
abbrev PendulumScale := @exercise_8_3_7_f_pendulum
abbrev OrbitScale := @exercise_8_3_7_g
abbrev KeplerExponent := @exercise_8_3_7_h

end
end Zorich.MathematicalAnalysis1.Chapter08
