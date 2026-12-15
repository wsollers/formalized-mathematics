import Zorich.MathematicalAnalysis1.Chapter05.Differential

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Filter Topology Set Asymptotics Real
variable (x r ω t : ℝ)

-- 204:14-44 example SineRate | Sine has cosine as derivative.
theorem example_5_1_1 : HasDerivAt sin (cos x) x := hasDerivAt_sin x

-- 204:45-72 example CosineRate | Cosine has negative sine as derivative.
theorem example_5_1_2 : HasDerivAt cos (-sin x) x := hasDerivAt_cos x

-- 204:73-96 example HorizontalSpeed | Differentiate the scaled cosine coordinate, including zero frequency.
theorem example_5_1_3 : HasDerivAt (fun t => r*cos (ω*t)) (-r*ω*sin (ω*t)) t := by
  convert! (((hasDerivAt_id' t).const_mul ω).cos.const_mul r) using 1
  ring

-- 204:97-205:5 example VerticalSpeed | Scaled sine coordinate.
theorem example_5_1_4 : HasDerivAt (fun t => r*sin (ω*t)) (r*ω*cos (ω*t)) t := by
  convert! (((hasDerivAt_id' t).const_mul ω).sin.const_mul r) using 1
  ring

-- 205:6-33 example PlaneKinematics | First and second component rates assemble into velocity and acceleration.
theorem example_5_1_5 {x y u v : ℝ → ℝ} {a b : ℝ}
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    let R := fun s => (x s,y s)
    deriv R t = (u t,v t) ∧ HasDerivAt (deriv R) (a,b) t := by
  have e := funext fun s => ((hx s).prodMk (hy s)).deriv
  exact ⟨congrFun e t,by rw [e]; exact hu.prodMk hv⟩

-- 205:34-206:20 claim CircularMotion | Arbitrary phase, constant radius, tangent velocity and acceleration toward the center with magnitude speed²/r.
theorem p205_l34 (α : ℝ) (hr : 0 < r) :
    let R := fun s => (r*cos (ω*s+α),r*sin (ω*s+α))
    let V := fun s => (-ω*(R s).2,ω*(R s).1)
    HasDerivAt R (V t) t ∧ HasDerivAt V ((-ω^2) • R t) t ∧
    (R t).1^2+(R t).2^2 = r^2 ∧ (V t).1*(R t).1+(V t).2*(R t).2 = 0 ∧
    ((V t).1^2+(V t).2^2)/r = ω^2*r := by
  dsimp
  have h := ((hasDerivAt_id' t).const_mul ω).add_const α
  have u := h.cos.const_mul r
  have v := h.sin.const_mul r
  refine ⟨?_,?_,?_,by ring,?_⟩
  · convert u.prodMk v using 1; ext <;> simp <;> ring
  · convert (v.const_mul (-ω)).prodMk (u.const_mul ω) using 1; ext <;> simp <;> ring
  · linear_combination r^2 * sin_sq_add_cos_sq (ω*t+α)
  field_simp
  linear_combination ω^2 * sin_sq_add_cos_sq (ω*t+α)

-- 206:21-26 example SatelliteSpeed | Speed in metres per second for the rounded input data.
theorem p206_l21 (v : ℝ) (hv : 0 ≤ v) (h : v^2 = 10*(6400*1000)) : v = 8000 := by
  nlinarith

-- 206:27-57 example MirrorTangent | (5.25) Tangent of the parabolic mirror.
theorem example_5_1_6 {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun z => z^2/(2*p)) (x/p) x := by
  convert! ((hasDerivAt_id' x).pow 2).div_const (2*p) using 1
  norm_num <;> field_simp <;> ring

-- 206:4-207:51 figure MirrorReflection | Fig. 5.4: normal orthogonality, focal length and equal projections of the two unit rays.
theorem figure_5_4 {p : ℝ} (hp : 0 < p) :
    let y := x^2/(2*p)
    let l := p/2+y;
    -x/p + x/p = 0 ∧ 0 < l ∧ x^2+(p/2-y)^2 = l^2 ∧
      (-x/l)*(-x/p)+(p/2-y)/l = 1 := by
  dsimp
  have h : 0 < p/2+x^2/(2*p) := by positivity
  refine ⟨by ring,h,?_,?_⟩ <;> field_simp <;> ring

-- 207:15-33 open claim p207_l15 | The two norm denominators are interchanged. At p=2 and the vertex the focal distance is one, but at p=4 it is two; normalize each ray separately.
-- 207:15-33 counterexample MirrorDenominator | At the vertex for p=4 the misnormalized vertical projection is one half rather than one.
theorem p207_l15_obstruction : (1:ℝ) / Real.sqrt (0^2 + (4/2-0)^2) ≠ 1 := by
  rw [show (0:ℝ)^2+(4/2-0)^2 = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

def ripple (x : ℝ) := x^2*sin x⁻¹

-- 207:52-77 example OscillatingContact | At zero the horizontal tangent meets the graph again arbitrarily near the origin.
theorem example_5_1_7 : HasDerivAt ripple 0 0 ∧
    ∀ ε : ℝ, 0 < ε → ∃ z ∈ Ioo 0 ε, ripple z = 0 := by
  constructor
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' ?_ (show Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h hn
    have k : h ≠ 0 := hn
    simp only [ripple,zero_add,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,smul_eq_mul]
    rw [show h⁻¹*(h^2*sin h⁻¹) = h*sin h⁻¹ by field_simp,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  intro ε h
  obtain ⟨n,hn⟩ := exists_nat_gt (ε⁻¹/π)
  have k := (div_lt_iff₀ pi_pos).mp hn
  have l := lt_trans (inv_pos.mpr h) k
  exact ⟨_,⟨inv_pos.mpr l,(inv_lt_comm₀ l h).mpr k⟩,by simp [ripple,sin_nat_mul_pi]⟩

-- 207:78-85 claim DerivativeContinuity | Differentiability entails relative continuity.
theorem p207_l78 {E : Set ℝ} {f : ℝ → ℝ} (h : DifferentiableWithinAt ℝ f E x) :
    ContinuousWithinAt f E x := h.continuousWithinAt

-- 208:4-4 figure RippleEnvelope | Fig. 5.5: the oscillation is contained between the two parabolas.
theorem figure_5_5 : |ripple x| ≤ x^2 := by
  rw [ripple,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)

-- 208:5-30 example AbsoluteCorner | Fig. 5.6: continuous modulus has opposite left and right slopes at zero.
theorem example_5_1_8 : Continuous (abs : ℝ → ℝ) ∧
    Tendsto (fun x : ℝ => |x|/x) (𝓝[<] 0) (𝓝 (-1)) ∧
    Tendsto (fun x : ℝ => |x|/x) (𝓝[>] 0) (𝓝 1) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  refine ⟨continuous_abs,tendsto_const_nhds.congr' ?_,tendsto_const_nhds.congr' ?_,
    not_differentiableAt_abs_zero⟩
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp [abs_of_neg hx,neg_div,hx.ne]
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp [abs_of_pos hx,hx.ne']

-- 208:31-45 example ExponentialRate | Exponential derivative and its first-order increment.
theorem example_5_1_9 : HasDerivAt exp (exp x) x := hasDerivAt_exp x

-- 208:46-209:17 open example example_5_1_10 | The first expansion uses a^h in place of a^x. For a=2, x=1 the asserted slope would be log 2, not twice that.
-- 208:46-209:17 correction FixedBaseRate | Coefficient for a positive fixed base, as in the subsequent calculation.
theorem example_5_1_10_corrected {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun z : ℝ => a^z) (a^x*log a) x := (hasStrictDerivAt_const_rpow ha x).hasDerivAt

-- 208:46-48 counterexample WrongBaseExponent | The coefficient depending on h converges to the wrong derivative at one.
theorem example_5_1_10_obstruction :
    Tendsto (fun h : ℝ => (2:ℝ)^h*log 2) (𝓝 0) (𝓝 (log 2)) ∧
    ¬ HasDerivAt (fun z : ℝ => (2:ℝ)^z) (log 2) 1 := by
  constructor
  · simpa using (example_5_1_10_corrected 0 (by norm_num : (0:ℝ) < 2)).continuousAt.tendsto.mul_const (log 2)
  intro h
  have e := h.unique (example_5_1_10_corrected 1 (by norm_num))
  rw [rpow_one] at e
  linarith [log_pos (by norm_num : (1:ℝ) < 2)]

-- 209:18-51 example AbsoluteLogRate | On either component away from zero the rate is reciprocal.
theorem example_5_1_11 (hx : x ≠ 0) : HasDerivAt (fun z => log |z|) (1/x) x := by
  simpa [log_abs,one_div] using hasDerivAt_log hx

-- 209:52-98 example LogBaseRate | Change of base with nonunit positive base.
theorem example_5_1_12 (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) (hn : a ≠ 1) :
    HasDerivAt (fun z => logb a |z|) (1/(x*log a)) x := by
  simpa [logb,div_eq_mul_inv,mul_comm] using (example_5_1_11 x hx).div_const (log a)

abbrev SineRate := @example_5_1_1
abbrev CosineRate := @example_5_1_2
abbrev HorizontalSpeed := @example_5_1_3
abbrev VerticalSpeed := @example_5_1_4
abbrev PlaneKinematics := @example_5_1_5
abbrev CircularMotion := @p205_l34
abbrev SatelliteSpeed := @p206_l21
abbrev MirrorTangent := @example_5_1_6
abbrev MirrorReflection := @figure_5_4
abbrev MirrorDenominator := @p207_l15_obstruction
abbrev OscillatingContact := @example_5_1_7
abbrev DerivativeContinuity := @p207_l78
abbrev RippleEnvelope := @figure_5_5
abbrev AbsoluteCorner := @example_5_1_8
abbrev ExponentialRate := @example_5_1_9
abbrev FixedBaseRate := @example_5_1_10_corrected
abbrev WrongBaseExponent := @example_5_1_10_obstruction
abbrev AbsoluteLogRate := @example_5_1_11
abbrev LogBaseRate := @example_5_1_12

end
end Zorich.MathematicalAnalysis1.Chapter05
