import Zorich.MathematicalAnalysis1.Chapter05.ComplexProblems
import Zorich.MathematicalAnalysis1.Chapter05.Curvature

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Filter Topology Real
variable {a b r g t m k α ω : ℝ} {M V f : ℝ → ℝ}

lemma constantOnSegment (f : ℝ → ℝ) (h : ∀ x ∈ Icc a b, HasDerivAt f 0 x)
    (hab : a ≤ b) : f b = f a :=
  (corollary_5_3_2 (fun x hx => (h x hx).continuousAt.continuousWithinAt)).mp
    (fun x hx => h x (Ioo_subset_Icc_self hx)) _ (right_mem_Icc.mpr hab) _ (left_mem_Icc.mpr hab)

lemma invariant (f : ℝ → ℝ) (h : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) x y

-- 308:33-309:29 figure VariableMassBalance | Fig. 5.33: a finite momentum balance with vanishing velocity error gives the increment identity.
theorem figure_5_33 (m M v V ω e : ℝ) (h : m*v = M*V+(v-ω)*(m-M)+e*(m-M)) :
    M*(V-v) = (-ω+e)*(M-m) := by linarith

-- 309:30-43 claim VariableMassRate | (5.136) Limit of the balance at a differentiability point.
theorem p309_l30 {e : ℝ → ℝ} {u v : ℝ} (hm : HasDerivAt M u t) (hv : HasDerivAt V v t)
    (he : Tendsto e (𝓝[≠] t) (𝓝 0)) (k : ∀ᶠ x in 𝓝[≠] t,
      M x*(V x-V t) = (-ω+e x)*(M x-M t)) : M t*v = -ω*u := by
  have l := (hm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))).mul
    (hasDerivAt_iff_tendsto_slope.mp hv)
  have q := (he.const_add (-ω)).mul (hasDerivAt_iff_tendsto_slope.mp hm)
  rw [add_zero] at q
  apply tendsto_nhds_unique l
  apply q.congr'
  filter_upwards [k] with x hx
  simpa only [Pi.mul_apply,slope_def_field,mul_div_assoc] using congrArg (fun z => z/(x-t)) hx.symm

-- 309:44-310:7 claim IntegratedMassLaw | (5.137–139) Positive differentiable mass on [0,t]; no division by its derivative.
theorem p309_l44 (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, 0 < M x ∧ ∃ u v, HasDerivAt M u x ∧ HasDerivAt V v x ∧ M x*v = -ω*u) :
    V t = V 0+ω*log (M 0/M t) := by
  have e := constantOnSegment (fun x => V x+ω*log (M x)) (a := 0) (b := t) (by
    intro x hx
    obtain ⟨p,u,v,l,r,k⟩ := h x hx
    convert! r.add ((l.log p.ne').const_mul ω) using 1
    field_simp; linarith) ht
  rw [log_div (h 0 ⟨le_rfl,ht⟩).1.ne' (h t ⟨ht,le_rfl⟩).1.ne']; linarith

-- 310:8-27 claim LogRatioInversion | Invert the positive mass ratio for zero initial velocity.
theorem p310_l08 (hm : 0 < m) (hr : 0 ≤ r) (hw : 0 < ω) :
    let v := ω*log ((m+r)/m)
    v = ω*log (1+r/m) ∧ r = m*(exp (v/ω)-1) := by
  dsimp
  rw [mul_div_cancel_left₀ _ hw.ne',exp_log (by positivity)]
  constructor
  · rw [add_div,div_self hm.ne']
  field_simp <;> ring

-- 310:28-311:7 claim HydrostaticBalance | (5.140) Unit-column finite balance with constant g (note 28) and an intermediate height tending to the base height.
theorem p310_l28 {ρ ξ : ℝ → ℝ} (hc : ContinuousAt ρ a) (k : Tendsto ξ (𝓝[≠] a) (𝓝 a))
    (h : ∀ᶠ x in 𝓝[≠] a, f x-f a = -g*ρ (ξ x)*(x-a)) : HasDerivAt f (-g*ρ a) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((hc.tendsto.comp k).const_mul (-g)).congr'
  filter_upwards [h,self_mem_nhdsWithin] with x e (hx : x ≠ a)
  rw [slope_def_field,e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]; rfl

-- 311:8-33 claim GasElimination | (5.141–143) Eliminate molar volume at positive absolute temperature.
theorem p311_l08 (P V R T M : ℝ) (hv : 0 < V) (hr : 0 < R) (ht : 0 < T) (hm : 0 < M)
    (h : P*V/T = R) :
    P = R*T/M*(M/V) ∧ -g*(M/V) = -g/(R*T/M)*P := by
  field_simp at h ⊢
  constructor <;> nlinarith [congrArg (fun z => g*z) h]

-- 316:32-317:7 claim LinearRateSolution | (5.152) Every solution with given initial value agrees with the exponential on the interval, including zero data.
theorem p316_l32 (ht : 0 ≤ t) (h : ∀ x ∈ Icc 0 t, HasDerivAt f (α*f x) x) :
    f t = f 0*exp (α*t) := by
  have e := constantOnSegment (fun x => f x*exp (-(α*x))) (a := 0) (b := t) (by
    intro x hx
    convert! (h x hx).mul (((hasDerivAt_id' x).const_mul α).neg.exp) using 1; ring) ht
  simpa [exp_neg,← div_eq_mul_inv,div_eq_iff (exp_ne_zero _)] using e

-- 311:34-312:8 claim IsothermalPressure | (5.144) Constant temperature parameter on a nonnegative height interval.
theorem p311_l34 (ht : 0 ≤ t) (h : ∀ x ∈ Icc 0 t, HasDerivAt f (-g/r*f x) x) :
    f t = f 0*exp (-g/r*t) := p316_l32 ht h

-- 312:9-17 example PressureScale | Approximate model, not an atmospheric measurement (note 31); signed heights in meters.
theorem p312_l09 : exp (-10/78000*7800) = (exp 1)⁻¹ ∧ exp (-10/78000*(-7800)) = exp 1 := by
  norm_num [exp_neg]

-- 312:18-34 claim ExponentialDecay | (5.145) The continuum model assumes a decay rate, not a discrete event count.
theorem p312_l18 (ht : 0 ≤ t) (h : ∀ x ∈ Icc 0 t, HasDerivAt f (-k*f x) x) :
    f t = f 0*exp (-k*t) := p316_l32 ht h

-- 312:35-41 definition HalfLife | Unique halving time for a positive initial amount and rate.
theorem p312_l35 (hk : 0 < k) (hm : 0 < m) :
    m*exp (-k*t) = m/2 ↔ t = log 2/k := by
  rw [show m/2 = m*exp (-(log 2)) by rw [exp_neg,exp_log (by norm_num)]; ring,
    mul_right_inj' hm.ne',exp_eq_exp,eq_div_iff hk.ne']
  constructor <;> intro h <;> linarith

-- 313:15-54 claim AbstractNetRate | (5.146–147) First-order relative increment gives the constant coefficient law.
theorem p313_l15 (h : (fun y => f y-f t-α*f t*(y-t)) =o[𝓝 t] (fun y => y-t)) :
    HasDerivAt f (α*f t) t := by
  rw [hasDerivAt_iff_isLittleO]; simpa [smul_eq_mul,mul_comm] using h

-- 313:55-314:15 claim RateSign | Positive initial data: the sign of a constant coefficient classifies growth, decay and equilibrium.
theorem p313_l55 (hm : 0 < m) :
    (0 < α → StrictMono (fun x => m*exp (α*x))) ∧
    (α < 0 → StrictAnti (fun x => m*exp (α*x))) ∧
    (α = 0 → ∀ x : ℝ, m*exp (α*x) = m) := by
  exact ⟨fun p _ _ h => mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h p)) hm,
    fun p _ _ h => mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_neg_left h p)) hm,
    fun p => by simp [p]⟩

-- 314:19-54 claim AffineRate | (5.148) Solve the forced equation without logarithms at equilibria, including zero coefficient.
theorem p314_l19 (ht : 0 ≤ t) (h : ∀ x ∈ Icc 0 t, HasDerivAt f (α*f x+b) x) :
    f t = if α = 0 then f 0+b*t else (f 0+b/α)*exp (α*t)-b/α := by
  split_ifs with e
  · subst α
    have k := constantOnSegment (fun x => f x-b*x) (a := 0) (b := t) (by
      intro x hx; simpa [Pi.sub_def] using (h x hx).sub ((hasDerivAt_id' x).const_mul b)) ht
    linarith
  have k := p316_l32 (α := α) (f := fun x => f x+b/α) ht (by
    intro x hx; convert! (h x hx).add_const (b/α) using 1; field_simp <;> ring)
  linarith

-- 314:55-62 claim StableAffineLimit | The negative-rate solution tends to the unique stationary value.
theorem p314_l55 (h : α < 0) :
    Tendsto (fun x => (m+b/α)*exp (α*x)-b/α) atTop (𝓝 (-b/α)) := by
  have k := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)
  simpa [Function.comp_def,neg_div] using (k.const_mul (m+b/α)).sub_const (b/α)

-- 314:63-315:18 claim NearSurfaceGravity | Inverse-square force approaches the constant surface value as height tends to zero.
theorem p314_l63 (G M m R : ℝ) (h : 0 < R) :
    Tendsto (fun x : ℝ => G*(M*m)/(R+x)^2) (𝓝 0) (𝓝 (G*(M*m)/R^2)) := by
  simpa using (show ContinuousAt (fun x : ℝ => G*(M*m)/(R+x)^2) 0 by
    fun_prop (disch := positivity)).tendsto

-- 315:19-316:8 claim DragVelocity | (5.150–151) Terminal component and exponentially vanishing transient.
theorem p315_l19 (hm : 0 < m) (ha : 0 < α) (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, HasDerivAt V ((m*g-α*V x)/m) x) :
    V t = m/α*g+(V 0-m/α*g)*exp (-α/m*t) := by
  have k := p314_l19 (f := V) (α := -α/m) (b := g) ht (by
    intro x hx; convert! h x hx using 1; field_simp <;> ring)
  rw [if_neg (div_ne_zero (neg_ne_zero.mpr ha.ne') hm.ne')] at k
  rw [k]; field_simp <;> ring

-- 316:4-8 claim TerminalDragSpeed | The transient decays at large positive time.
theorem p316_l04 (hm : 0 < m) (ha : 0 < α) (v g : ℝ) :
    Tendsto (fun t : ℝ => m/α*g+(v-m/α*g)*exp (-α/m*t)) atTop (𝓝 (m/α*g)) := by
  have k : Tendsto (fun t : ℝ => -α/m*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hm)
  simpa using ((tendsto_exp_atBot.comp k).const_mul (v-m/α*g)).const_add (m/α*g)

-- 316:6-9 claim ZeroDragLimit | Take the slope of the exponential transient in the drag parameter, avoiding evaluation at the singular coefficient.
theorem p316_l06 (hm : 0 < m) (v g t : ℝ) :
    Tendsto (fun α : ℝ => m/α*g+(v-m/α*g)*exp (-α/m*t)) (𝓝[≠] 0) (𝓝 (v+g*t)) := by
  let E := fun α : ℝ => exp (-α/m*t)
  have d : HasDerivAt E (-1/m*t) 0 := by
    simpa [E] using ((((hasDerivAt_id' (0:ℝ)).neg.div_const m).mul_const t).exp)
  have k := (d.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).const_mul v
  have l := k.sub ((hasDerivAt_iff_tendsto_slope.mp d).const_mul (m*g))
  rw [show E 0 = 1 by simp [E],show v*1-m*g*(-1/m*t) = v+g*t by field_simp <;> ring] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with α hα
  have p : α ≠ 0 := hα
  simp only [slope_def_field,E,neg_zero,zero_div,zero_mul,exp_zero,sub_zero]
  field_simp <;> ring
-- 316:9-22 example DescentEstimate | Linear model with unit time scale gives a value between 11.9 and 12.1 at three time units.
theorem p316_l09 : 10+40*exp (-3) ∈ Ioo (11.9:ℝ) 12.1 := by
  rw [exp_neg,show exp 3 = exp 1^3 by simpa using exp_nat_mul 1 3]
  have l := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : 3 ≠ 0)
  have u := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by decide : 3 ≠ 0)
  rw [mem_Ioo]; constructor <;> field_simp <;> linarith

def quadraticDescent (t : ℝ) := 10*(3*exp (2*t)+2)/(3*exp (2*t)-2)

-- 316:23-30 claim QuadraticDescent | With g=10 and the same terminal speed, start above equilibrium at 50. The three-second speed is below 10.1 rather than about 12.
theorem p316_l23 : quadraticDescent 0 = 50 ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt quadraticDescent (10-quadraticDescent t^2/10) t) ∧
    quadraticDescent 3 ∈ Ioo 10 (10.1:ℝ) ∧ quadraticDescent 3 < 10+40*exp (-3) := by
  refine ⟨by norm_num [quadraticDescent],?_,?_⟩
  · intro t ht
    have r : 0 < 3*exp (2*t)-2 := by linarith [one_le_exp_iff.mpr (by linarith : 0 ≤ 2*t)]
    have d := ((hasDerivAt_id' t).const_mul 2).exp.const_mul 3
    convert! ((d.add_const 2).const_mul 10).div (d.sub_const 2) r.ne' using 1
    unfold quadraticDescent; field_simp <;> ring
  have a : (2.7:ℝ)^6 < exp (2*3) := by
    rw [show (2:ℝ)*3 = ((6:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) (by decide)
  have b : 0 < 3*exp (2*3)-2 := by norm_num at a ⊢; linarith
  have c : quadraticDescent 3 ∈ Ioo 10 (10.1:ℝ) := by
    unfold quadraticDescent
    exact ⟨(lt_div_iff₀ b).mpr (by linarith),(div_lt_iff₀ b).mpr (by linarith)⟩
  exact ⟨c,by linarith [c.2,p316_l09.1]⟩
-- 317:8-34 claim NormalizeRate | Rescale nonzero coefficients to one.
theorem p317_l08 (ha : α ≠ 0) (h : HasDerivAt f (α*f (t/α)) (t/α)) :
    HasDerivAt (fun x => f (x/α)) (f (t/α)) t := by
  convert! h.comp t ((hasDerivAt_id' t).div_const α) using 1; field_simp

-- 317:35-318:41 claim EulerApproximation | (5.153–154) Exponential is the unit initial-value solution and the Euler limit.
theorem p317_l35 (h : ∀ t, HasDerivAt f (f t) t) (e : f 0 = 1) (x : ℝ) :
    f x = exp x ∧ Tendsto (fun n : ℕ => (1+x/n)^n) atTop (𝓝 (f x)) := by
  have k := invariant (fun t => f t*exp (-t)) (by
    intro t; convert! (h t).mul (hasDerivAt_id' t).neg.exp using 1; ring) x 0
  have q : f x = exp x := by simpa [e,exp_neg,← div_eq_mul_inv,div_eq_iff (exp_ne_zero _)] using k
  exact ⟨q,q.symm ▸ tendsto_one_add_div_pow_exp x⟩

-- 318:4-52 figure EulerPolygon | Fig. 5.34: forward-Euler node values obey the tangent update and lie below exp for h≥0.
theorem figure_5_34 (k : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    (1+h)^(k+1) = (1+h)^k+(1+h)^k*h ∧ (1+h)^k ≤ exp (k*h) := by
  rw [pow_succ,exp_nat_mul]
  exact ⟨by ring,pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp h]) _⟩

-- 318:53-319:15 claim EulerCoefficients | (5.155) The unique normalized solution is represented by the factorial series.
theorem p318_l53 (h : ∀ t, HasDerivAt f (f t) t) (e : f 0 = 1) (x : ℝ) :
    HasSum (fun n : ℕ => x^n/n.factorial) (f x) := by
  rw [(p317_l35 h e x).1]; exact Chapter03.p165_l29 x

-- 319:16-27 claim ComplexExponentialUniqueness | Complex independent variable; use an integrating factor on ℂ.
theorem p319_l16 {F : ℂ → ℂ} (h : ∀ z, HasDerivAt F (F z) z) (e : F 0 = 1) :
    F = Complex.exp := by
  have v (z : ℂ) : HasDerivAt (fun w => F w*Complex.exp (-w)) 0 z := by
    convert! (h z).mul (hasDerivAt_id' z).neg.cexp using 1; ring
  ext1 z
  have k := is_const_of_deriv_eq_zero (fun w => (v w).differentiableAt)
    (fun w => (v w).deriv) z 0
  simpa [e,Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] using k

abbrev VariableMassBalance := @figure_5_33
abbrev VariableMassRate := @p309_l30
abbrev IntegratedMassLaw := @p309_l44
abbrev LogRatioInversion := @p310_l08
abbrev HydrostaticBalance := @p310_l28
abbrev GasElimination := @p311_l08
abbrev LinearRateSolution := @p316_l32
abbrev IsothermalPressure := @p311_l34
abbrev PressureScale := @p312_l09
abbrev ExponentialDecay := @p312_l18
abbrev HalfLife := @p312_l35
abbrev AbstractNetRate := @p313_l15
abbrev RateSign := @p313_l55
abbrev AffineRate := @p314_l19
abbrev StableAffineLimit := @p314_l55
abbrev NearSurfaceGravity := @p314_l63
abbrev DragVelocity := @p315_l19
abbrev TerminalDragSpeed := @p316_l04
abbrev ZeroDragLimit := @p316_l06
abbrev DescentEstimate := @p316_l09
abbrev QuadraticDescent := @p316_l23
abbrev NormalizeRate := @p317_l08
abbrev EulerApproximation := @p317_l35
abbrev EulerPolygon := @figure_5_34
abbrev EulerCoefficients := @p318_l53
abbrev ComplexExponentialUniqueness := @p319_l16

end
end Zorich.MathematicalAnalysis1.Chapter05
