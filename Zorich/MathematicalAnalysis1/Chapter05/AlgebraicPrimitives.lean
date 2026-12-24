import Zorich.MathematicalAnalysis1.Chapter05.RationalPrimitives

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Polynomial Filter Topology
variable {a b c d x y u t k h : ℝ}

-- 342:25-47 claim ParametricPrimitive | Pull back the primitive along a parametrization of the selected branch.
theorem p342_l25 (R : ℝ → ℝ → ℝ) (F X Y f : ℝ → ℝ) (e : f (X t) = Y t)
    (p : HasDerivAt F (R (X t) (f (X t))) (X t)) (q : HasDerivAt X x t) :
    HasDerivAt (F ∘ X) (R (X t) (Y t)*x) t := by rw [← e]; exact p.comp t q

-- 342:48-65 claim RadicalMobius | Recover x from the nth root on any invertible chart; a constant ratio is a separate case.
theorem p342_l48 (n : ℕ) (r : c*x+d ≠ 0) (s : a-c*t^n ≠ 0) (e : t^n = (a*x+b)/(c*x+d)) :
    x = (d*t^n-b)/(a-c*t^n) := by
  rw [eq_div_iff r] at e; rw [eq_div_iff s]; nlinarith

def cubeChart (t : ℝ) := (t^3+1)/(1-t^3)
def cubeAnswer (t : ℝ) := 2*t/(1-t^3)+2/3*log |1-t|-1/3*log (t^2+t+1)-
  2/√3*arctan ((2*t+1)/√3)

-- 342:66-343:58 example CubeRootPrimitive | In the real cube-root chart, derivative with respect to t is t times the Jacobian, including t=0.
theorem example_5_7_19 (e : 1-t^3 ≠ 0) :
    (cubeChart t-1)/(cubeChart t+1) = t^3 ∧
    HasDerivAt cubeChart (6*t^2/(1-t^3)^2) t ∧
    HasDerivAt cubeAnswer (t*(6*t^2/(1-t^3)^2)) t := by
  have z : 1-t ≠ 0 := by intro k; apply e; rw [show t = 1 by linarith]; norm_num
  have p : 0 < t^2+t+1 := by nlinarith [sq_nonneg (t+1/2)]
  have d := hasDerivAt_id' t
  have w := hasDerivAt_pow 3 t
  refine ⟨?_,?_,?_⟩
  · unfold cubeChart
    rw [show (t^3+1)/(1-t^3)+1 = 2/(1-t^3) by field_simp <;> ring]
    field_simp <;> ring
  · convert! (w.add_const 1).div (w.const_sub 1) e using 1; norm_num; field_simp <;> ring
  have l := (example_5_2_6 (d.const_sub 1) z).const_mul (2/3)
  have r := ((((d.pow 2).add d).add_const 1).log p.ne').const_mul (1/3)
  have j := ((example_5_2_11 _).comp t (((d.const_mul 2).add_const 1).div_const (√3))).const_mul (2/√3)
  convert! ((((d.const_mul 2).div (w.const_sub 1) e).add l).sub r).sub j using 1
  have m : 1-t^3 = (1-t)*(t^2+t+1) := by ring
  have p₁ : 1+t+t^2 ≠ 0 := by linarith
  have p₂ : 1+t*2+t^2*3+t^3*2+t^4 ≠ 0 := by
    rw [show 1+t*2+t^2*3+t^3*2+t^4 = (1+t+t^2)^2 by ring]
    exact pow_ne_zero _ p₁
  simp only [Pi.add_apply,Pi.pow_apply]; norm_num; rw [m]; field_simp <;> ring_nf <;> norm_num [sq_sqrt] <;> field_simp [p₁,p₂] <;> ring

private def cubicIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : ℝ => x^3) (by decide : Odd 3).strictMono_pow (by
    intro x
    rcases le_total 0 x with h|h
    · exact ⟨_,Real.rpow_inv_natCast_pow h (by decide : 3 ≠ (0:ℕ))⟩
    have k := Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) (by decide : 3 ≠ (0:ℕ))
    exact ⟨-((-x)^((↑(3:ℕ):ℝ)⁻¹)),by dsimp only; rw [neg_pow,k]; norm_num⟩)

def cubeParameter (x : ℝ) := cubicIso.symm ((x-1)/(x+1))

private lemma cubeParameter_spec (x : ℝ) (h : x+1 ≠ 0) :
    cubeParameter x ^ 3 = (x-1)/(x+1) ∧ 1-cubeParameter x^3 ≠ 0 ∧
    cubeChart (cubeParameter x) = x := by
  have e : cubeParameter x^3 = (x-1)/(x+1) := cubicIso.apply_symm_apply _
  have k : 1-(x-1)/(x+1) ≠ 0 := by
    rw [show 1-(x-1)/(x+1) = 2/(x+1) by field_simp <;> ring]
    exact div_ne_zero (by norm_num) h
  refine ⟨e,by rwa [e],?_⟩
  rw [cubeChart,e,div_eq_iff k]; field_simp <;> ring

-- 343:44-58 claim CubeRootBackSubstitution | Recover the derivative in x, including x=1 where the chart derivative vanishes, by a punctured quotient in t.
theorem p343_l44 (hx : x ≠ -1) :
    cubeParameter x ^ 3 = (x-1)/(x+1) ∧
    HasDerivAt (cubeAnswer ∘ cubeParameter) (cubeParameter x) x := by
  have h : x+1 ≠ 0 := by intro e; apply hx; linarith
  obtain ⟨e,p,q⟩ := cubeParameter_spec x h
  let a := cubeParameter x
  let J := fun t : ℝ => 6*t^2/(1-t^3)^2
  have c : ContinuousAt cubeParameter x := cubicIso.symm.continuous.continuousAt.comp
    ((continuousAt_id.sub_const (1:ℝ)).div (continuousAt_id.add_const 1) h)
  have l : Tendsto cubeParameter (𝓝[≠] x) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact c.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((continuousAt_id.add_const (1:ℝ)).eventually_ne h)] with y hy k
    intro eq
    exact hy (((cubeParameter_spec y k).2.2.symm.trans (congrArg cubeChart
      (show cubeParameter y = a from eq))).trans q)
  have v : ∀ᶠ t in 𝓝[≠] a, 1-t^3 ≠ 0 :=
    mem_nhdsWithin_of_mem_nhds ((continuousAt_const.sub (continuousAt_id.pow 3)).eventually_ne p)
  have z : ∀ᶠ t in 𝓝[≠] a, J t ≠ 0 := by
    have nz : ∀ᶠ t in 𝓝[≠] a, t ≠ 0 := by
      by_cases b : a = 0
      · rw [b]; exact self_mem_nhdsWithin
      exact mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds b)
    filter_upwards [v,nz] with t ht nt
    unfold J; exact div_ne_zero (by positivity) (pow_ne_zero _ ht)
  have d := (example_5_7_19 p).2
  have r : Tendsto (fun t => (cubeAnswer t-cubeAnswer a)/(cubeChart t-cubeChart a))
      (𝓝[≠] a) (𝓝 a) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => t*J t) (g' := J)
    · exact v.mono fun t ht => (example_5_7_19 ht).2.2.sub_const _
    · exact v.mono fun t ht => (example_5_7_19 ht).2.1.sub_const _
    · exact z
    · simpa [a] using (d.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const (cubeAnswer a)
    · simpa [a] using (d.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const (cubeChart a)
    apply (show Tendsto (fun t : ℝ => t) (𝓝[≠] a) (𝓝 a) from
      tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [z] with t ht using (mul_div_cancel_right₀ t ht).symm
  refine ⟨e,hasDerivAt_iff_tendsto_slope.mpr ((r.comp l).congr' ?_)⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuousAt_id.add_const (1:ℝ)).eventually_ne h)]
    with y hy
  simp only [Function.comp_apply,slope_def_field,a,q,(cubeParameter_spec y hy).2.2]

-- 343:59-96 claim QuadraticRadicand | (5.183) Completed square; the signs of a and the residual determine the three nondegenerate real charts.
theorem p343_l59 (ha : a ≠ 0) (b c x : ℝ) :
    a*x^2+b*x+c = a*(x+b/(2*a))^2+(c-b^2/(4*a)) := by field_simp <;> ring

-- 343:97-124 claim EulerCharts | A line through a known point yields the rational second intersection for all finite slopes with t²≠a.
theorem p343_l97 {X Y : ℝ} (h : Y^2 = a*X^2+b*X+c) (p : y^2 = a*x^2+b*x+c)
    (q : y = Y+t*(x-X)) (l : x ≠ X) (r : t^2 ≠ a) :
    x = X+(2*a*X+b-2*t*Y)/(t^2-a) ∧ y = Y+t*((2*a*X+b-2*t*Y)/(t^2-a)) := by
  have k : x-X = (2*a*X+b-2*t*Y)/(t^2-a) := by
    rw [eq_div_iff (sub_ne_zero.mpr r)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr l)
    rw [q] at p
    linear_combination p-h
  exact ⟨by linarith,by rw [q,k]⟩

-- 343:125-344:5 claim UnitHyperbolaChart | The plus chart uses the branch with 1−u² positive.
theorem p343_l125 (h : 0 < 1-u^2) :
    √((2*u/(1-u^2))^2+1) = (1+u^2)/(1-u^2) ∧
    (1+u^2)/(1-u^2) = 2*u/(1-u^2)*u+1 := by
  constructor
  · apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp <;> ring
  field_simp <;> ring

-- 344:6-20 claim AlternativeCharts | Absolute values record the branch needed for sinh, cosh, sine or cosine substitution.
theorem p344_l06 (x : ℝ) :
    √(sinh x^2+1) = cosh x ∧ √(cosh x^2-1) = |sinh x| ∧
    √(1-sin x^2) = |cos x| ∧ √(1-cos x^2) = |sin x| := by
  rw [show sinh x^2+1 = cosh x^2 by linarith [cosh_sq_sub_sinh_sq x],
    show cosh x^2-1 = sinh x^2 by linarith [cosh_sq_sub_sinh_sq x],
    show 1-sin x^2 = cos x^2 by linarith [sin_sq_add_cos_sq x],
    show 1-cos x^2 = sin x^2 by linarith [sin_sq_add_cos_sq x]]
  simp [sqrt_sq_eq_abs,abs_of_pos (cosh_pos x)]

-- 344:21-91 example QuadraticRootPrimitive | Use u=t+√(1+t²)>0, t=x+1. The point u=1 is a genuine pole.
theorem example_5_7_20 (hu : 0 < u) (p : u-1 ≠ 0) :
    let X := fun t : ℝ => (t^2-1)/(2*t)-1
    let J := (1+1/u^2)/2
    X u+√((X u+1)^2+1) = u-1 ∧ HasDerivAt X J u ∧
    HasDerivAt (fun t => log |t-1|-log t/2+1/(2*t)) (J/(u-1)) u := by
  intro X J
  have d := hasDerivAt_id' u
  refine ⟨?_,?_,?_⟩
  · have e : √((X u+1)^2+1) = (u^2+1)/(2*u) := by
      apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      unfold X; field_simp <;> ring
    rw [e]; unfold X; field_simp <;> ring
  · convert! ((((d.pow 2).sub_const 1).div (d.const_mul 2) (by positivity)).sub_const 1) using 1
    unfold J; norm_num; field_simp <;> ring
  convert! ((example_5_2_6 (d.sub_const 1) p).sub ((hasDerivAt_log hu.ne').div_const 2)).add
    ((hasDerivAt_const u (1:ℝ)).div (d.const_mul 2) (by positivity)) using 1
  unfold J; field_simp <;> ring

-- 344:75-91 claim QuadraticBackSubstitution | The positive coordinate u has a differentiable inverse chart on each side of the pole.
theorem p344_l75 (h : x+√((x+1)^2+1) ≠ 0) :
    let U := fun x : ℝ => x+1+√((x+1)^2+1)
    HasDerivAt (fun y => log |U y-1|-log (U y)/2+1/(2*U y))
      (1/(x+√((x+1)^2+1))) x := by
  intro U
  let X := fun t : ℝ => (t^2-1)/(2*t)-1
  have p (y : ℝ) : 0 < U y := by
    unfold U
    have u : |y+1| < √((y+1)^2+1) := by
      rw [lt_sqrt (abs_nonneg _),sq_abs]; linarith
    linarith [neg_le_abs (y+1)]
  have q (y : ℝ) : X (U y) = y := by
    have e := p y
    unfold X; field_simp; unfold U; nlinarith [sq_sqrt (by positivity : 0 ≤ (y+1)^2+1)]
  have k : U x-1 = x+√((x+1)^2+1) := by unfold U; ring
  have v := (example_5_7_20 (p x) (by rwa [k])).2
  have j : (1+1/(U x)^2)/2 ≠ 0 := by positivity
  have d := HasDerivAt.of_local_left_inverse (show ContinuousAt U x by unfold U; fun_prop)
    (show HasDerivAt X ((1+1/(U x)^2)/2) (U x) from v.1) j (Eventually.of_forall q)
  convert! v.2.comp x d using 1
  rw [k]; field_simp

-- 344:92-106 definition EllipticClass | (5.184) Degree three or four is elliptic; higher degrees hyperelliptic. Restrict to P≥0 and avoid poles of R.
def p344_l92 (P : ℝ[X]) (R : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (hyper : Bool) :=
  (if hyper then 4 < P.natDegree else P.natDegree = 3 ∨ P.natDegree = 4) ∧
  p339_l49 R ∧ ∀ x, 0 ≤ P.eval x → f x = R x (√(P.eval x))

-- 344:103–345:4. The general Abel–Liouville obstruction remains
-- open (p344_l103). CubicIntegrals derives the canonical reduction
-- on cubic and quartic branches, allowing conjugate parameters.
-- 345:5-25 definition EllipticKernel | Common radical in (5.185–187) for 0<k<1.
def p345_l05 (k x : ℝ) := √((1-x^2)*(1-k^2*x^2))

-- 345:26-45 claim LegendreCharts | The three transformed integrands are F′, (F′−E′)/k² and Π′, with positive cosine and the third pole removed.
theorem p345_l26 (hk : k ∈ Ioo 0 1) (hc : 0 < cos x) (hp : 1+h*sin x^2 ≠ 0) :
    let r := √(1-k^2*sin x^2)
    cos x/p345_l05 k (sin x) = 1/r ∧
    sin x^2*cos x/p345_l05 k (sin x) = (1/r-r)/k^2 ∧
    cos x/((1+h*sin x^2)*p345_l05 k (sin x)) = 1/((1+h*sin x^2)*r) := by
  have e : 0 < 1-k^2*sin x^2 := by
    nlinarith [hk.1,hk.2,mul_nonneg (sq_nonneg k) (sq_nonneg (cos x)),
      congrArg (fun y => k^2*y) (sin_sq_add_cos_sq x)]
  have z := sqrt_pos.mpr e
  have k0 := hk.1
  dsimp [p345_l05]
  rw [show 1-sin x^2 = cos x^2 by linarith [sin_sq_add_cos_sq x],sqrt_mul (sq_nonneg _),sqrt_sq hc.le]
  refine ⟨by field_simp,?_,by field_simp⟩
  rw [mul_comm (k^2) (sin x^2)] at e z ⊢
  field_simp [z.ne',hc.ne',k0.ne']; rw [sq_sqrt e.le] <;> ring

-- 345:44-50 definition LegendrePrimitives | First and second kinds normalized at angle zero, in contrast to arbitrary additive constants.
def p345_l44 (k : ℝ) (F E : ℝ → ℝ) :=
  k ∈ Ioo 0 1 ∧ F 0 = 0 ∧ E 0 = 0 ∧
  definition_5_7_1 univ F (fun t => 1/√(1-k^2*sin t^2)) ∧
  definition_5_7_1 univ E (fun t => √(1-k^2*sin t^2))

-- 345:51-58 open claim p345_l51 | The inverse analogy concerns analytic continuation of the local inverse of the first-kind integral, not a global real inverse assertion.

abbrev ParametricPrimitive := @p342_l25
abbrev RadicalMobius := @p342_l48
abbrev CubeRootPrimitive := @example_5_7_19
abbrev CubeRootBackSubstitution := @p343_l44
abbrev QuadraticRadicand := @p343_l59
abbrev EulerCharts := @p343_l97
abbrev UnitHyperbolaChart := @p343_l125
abbrev AlternativeCharts := @p344_l06
abbrev QuadraticRootPrimitive := @example_5_7_20
abbrev QuadraticBackSubstitution := @p344_l75
abbrev EllipticClass := @p344_l92
abbrev EllipticKernel := @p345_l05
abbrev LegendreCharts := @p345_l26
abbrev LegendrePrimitives := @p345_l44

end
end Zorich.MathematicalAnalysis1.Chapter05
