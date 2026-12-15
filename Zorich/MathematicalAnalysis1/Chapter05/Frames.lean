import Zorich.MathematicalAnalysis1.Chapter05.Hyperbolic

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Filter Topology
variable {x y t : ℝ → ℝ} {s u v a b c d : ℝ}

-- 223:25-58 claim ParametricRate | Reparametrize with the local inverse at x(s); time must vary continuously there.
theorem p223_l25 (hx : HasDerivAt x u s) (hy : HasDerivAt y v s)
    (h : u ≠ 0) (k : t (x s) = s) (j : ContinuousAt t (x s))
    (e : ∀ᶠ z in 𝓝 (x s), x (t z) = z) :
    HasDerivAt (y ∘ t) (v/u) (x s) := by
  have tx := HasDerivAt.of_local_left_inverse j (by rw [k]; exact hx : HasDerivAt x u (t (x s))) h e
  rw [div_eq_mul_inv]
  exact (show HasDerivAt y v (t (x s)) by rwa [k]).comp _ tx

-- 223:59-225:48 example FrameVelocity | Example 15, (5.29–35): transform along the world line; transformed time must have nonzero rate.
theorem example_5_2_15 (hx : HasDerivAt x u s) (det : a*d-b*c ≠ 0) (hn : c*u+d ≠ 0)
    (k : t (c*x s+d*s) = s) (j : ContinuousAt t (c*x s+d*s))
    (e : ∀ᶠ z in 𝓝 (c*x s+d*s), c*x (t z)+d*t z = z) :
    HasDerivAt (fun z => a*x (t z)+b*t z) ((a*u+b)/(c*u+d)) (c*x s+d*s) := by
  have h (p q : ℝ) : HasDerivAt (fun z => p*x z+q*z) (p*u+q) s := by
    simpa [Pi.add_def] using (hx.const_mul p).add ((hasDerivAt_id' s).const_mul q)
  exact p223_l25 (h c d) (h a b) hn k j e

-- 224:90-225:53 claim GalileanAddition | Recovery by the inverse matrix and specialization to velocity addition.
theorem p224_l90 (x t v : ℝ) (h : a*d-b*c ≠ 0) :
    (d*(a*x+b*t)-b*(c*x+d*t))/(a*d-b*c) = x ∧
    (a*(c*x+d*t)-c*(a*x+b*t))/(a*d-b*c) = t ∧ (1*x+v)/(0*x+1) = x+v := by
  refine ⟨(div_eq_iff h).mpr ?_,(div_eq_iff h).mpr ?_,by simp⟩ <;> ring

-- 226:4-29 claim LightCone | (5.37–38) Equating the full interval, stronger than just preserving null directions.
theorem p226_l04 (a b c d k : ℝ) :
    (∀ x t : ℝ, (a*x+b*t)^2-k^2*(c*x+d*t)^2 = x^2-k^2*t^2) ↔
    a^2-k^2*c^2 = 1 ∧ a*b-k^2*c*d = 0 ∧ b^2-k^2*d^2 = -k^2 := by
  constructor
  · intro h
    have l := h 1 0; have r := h 0 1; have m := h 1 1
    refine ⟨by nlinarith,?_,by nlinarith⟩
    linear_combination (m-l-r)/2
  rintro ⟨l,m,r⟩ x t
  linear_combination x^2*l + 2*x*t*m + t^2*r

-- 226:30-58 claim Rapidity | (5.39–40) Normalize the two row signs to positive diagonal, then solve using arsinh.
theorem p226_l30 (k : ℝ) (hk : 0 < k) (ha : 0 < a) (hd : 0 < d)
    (l : a^2-k^2*c^2 = 1) (m : a*b-k^2*c*d = 0) (r : b^2-k^2*d^2 = -k^2) :
    ∃ φ, a = cosh φ ∧ b = k*sinh φ ∧ c = sinh φ/k ∧ d = cosh φ := by
  have e : a^2 = d^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
    linear_combination a^2*r - (a*b+k^2*c*d)*m + k^2*d^2*l
  have z : d = a := by nlinarith
  subst d
  have w : a = √(1+(k*c)^2) := by rw [show 1+(k*c)^2 = a^2 by nlinarith,sqrt_sq ha.le]
  refine ⟨arsinh (k*c),?_⟩
  rw [cosh_arsinh,sinh_arsinh]
  exact ⟨w,by apply mul_left_cancel₀ ha.ne'; linear_combination m,
    by field_simp, w⟩

-- 227:4-25 claim EinsteinAddition | (5.41–42) Identify the moving origin and divide through by the hyperbolic cosine.
theorem p227_l04 (k φ V t : ℝ) (hk : 0 < k) (hv : v = k*tanh φ) :
    cosh φ*(-v*t)+k*sinh φ*t = 0 ∧
    (cosh φ*V+k*sinh φ)/(sinh φ/k*V+cosh φ) = (V+v)/(1+v*V/k^2) := by
  rw [hv,tanh_eq_sinh_div_cosh]
  have hp := cosh_pos φ
  constructor
  · field_simp; ring
  rw [← div_div_div_cancel_right₀ hp.ne' (cosh φ*V+_) (sinh φ/k*V+_)]
  congr 1 <;> field_simp <;> ring

-- 227:26-47 claim ClassicalLimit | (5.43) Both transformed coordinates and the velocity approach the Galilean values.
theorem p227_l26 (x t V v : ℝ) :
    Tendsto (fun k : ℝ => (x+v*t)/√(1-(v/k)^2)) atTop (𝓝 (x+v*t)) ∧
    Tendsto (fun k : ℝ => (t+v/k^2*x)/√(1-(v/k)^2)) atTop (𝓝 t) ∧
    Tendsto (fun k : ℝ => (V+v)/(1+v*V/k^2)) atTop (𝓝 (V+v)) := by
  have z := tendsto_const_nhds.div_atTop (a := v) (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have r : Tendsto (fun k : ℝ => √(1-(v/k)^2)) atTop (𝓝 1) := by
    simpa [Pi.div_def] using (((tendsto_const_nhds.div_atTop (a := v) (tendsto_id (α := ℝ) (x := atTop))).pow 2).const_sub 1).sqrt
  refine ⟨by simpa [Pi.div_def] using (tendsto_const_nhds (x := x+v*t)).div r one_ne_zero,
    by simpa [Pi.div_def] using ((z.mul_const x).const_add t).div r one_ne_zero,?_⟩
  have w := tendsto_const_nhds.div_atTop (a := v*V) (tendsto_pow_atTop (by decide : 2 ≠ 0))
  simpa [Pi.div_def] using (tendsto_const_nhds (x := V+v)).div (w.const_add 1) (by norm_num)

abbrev ParametricRate := @p223_l25
abbrev FrameVelocity := @example_5_2_15
abbrev GalileanAddition := @p224_l90
abbrev LightCone := @p226_l04
abbrev Rapidity := @p226_l30
abbrev EinsteinAddition := @p227_l04
abbrev ClassicalLimit := @p227_l26

end
end Zorich.MathematicalAnalysis1.Chapter05
