import Zorich.MathematicalAnalysis1.Chapter05.Primitives

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Filter Topology
variable {x y v : ℝ} {F G : ℝ → ℝ}

-- 349:4-8 exercise ExponentialIntegralPrimitive | Ei′=exp(x)/x. A change in the first primitive adds a linear term to the second.
theorem exercise_5_7_6_a (h : x ≠ 0) (p : HasDerivAt F (exp x/x) x) :
    HasDerivAt (fun t => t*F t-exp t) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).sub (hasDerivAt_exp x) using 1; field_simp <;> ring

-- 349:9-12 exercise SineIntegralPrimitive | Si′=sin(x)/x.
theorem exercise_5_7_6_b (h : x ≠ 0) (p : HasDerivAt F (sin x/x) x) :
    HasDerivAt (fun t => t*F t+cos t) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).add (hasDerivAt_cos x) using 1; field_simp <;> ring

-- 349:13-16 exercise CosineIntegralPrimitive | Ci′=cos(x)/x.
theorem exercise_5_7_6_c (h : x ≠ 0) (p : HasDerivAt F (cos x/x) x) :
    HasDerivAt (fun t => t*F t-sin t) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).sub (hasDerivAt_sin x) using 1; field_simp <;> ring

-- 349:17-20 exercise HyperbolicSineIntegralPrimitive | Shi′=sinh(x)/x.
theorem exercise_5_7_6_d (h : x ≠ 0) (p : HasDerivAt F (sinh x/x) x) :
    HasDerivAt (fun t => t*F t-cosh t) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).sub (hasDerivAt_cosh x) using 1; field_simp <;> ring

-- 349:21-24 exercise HyperbolicCosineIntegralPrimitive | Chi′=cosh(x)/x.
theorem exercise_5_7_6_e (h : x ≠ 0) (p : HasDerivAt F (cosh x/x) x) :
    HasDerivAt (fun t => t*F t-sinh t) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).sub (hasDerivAt_sinh x) using 1; field_simp <;> ring

-- 349:25-27 exercise FresnelSinePrimitive | Book convention S′=sin(x²), without π/2 scaling.
theorem exercise_5_7_6_f (p : HasDerivAt F (sin (x^2)) x) :
    HasDerivAt (fun t => t*F t+cos (t^2)/2) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).add ((hasDerivAt_pow 2 x).cos.div_const 2) using 1
  norm_num; ring

-- 349:28-34 exercise FresnelCosinePrimitive | C′=cos(x²).
theorem exercise_5_7_6_g (p : HasDerivAt F (cos (x^2)) x) :
    HasDerivAt (fun t => t*F t-sin (t^2)/2) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).sub ((hasDerivAt_pow 2 x).sin.div_const 2) using 1
  norm_num; ring

-- 349:35-37 exercise GaussianPrimitive | Φ′=exp(−x²).
theorem exercise_5_7_6_h (p : HasDerivAt F (exp (-(x^2))) x) :
    HasDerivAt (fun t => t*F t+exp (-(t^2))/2) (F x) x := by
  convert! ((hasDerivAt_id' x).mul p).add ((hasDerivAt_pow 2 x).neg.exp.div_const 2) using 1
  norm_num; ring

-- 349:38-41 exercise LogarithmicIntegralPrimitive | li′=1/log(x), separately on (0,1) and (1,∞).
theorem exercise_5_7_6_i (h : 0 < x) (p : HasDerivAt F (1/log x) x)
    (q : HasDerivAt F (1/log (x^2)) (x^2)) (l : x ≠ 1) :
    HasDerivAt (fun t => t*F t-F (t^2)) (F x) x := by
  have k := log_ne_zero_of_pos_of_ne_one h l
  convert! ((hasDerivAt_id' x).mul p).sub (q.comp (h := fun t => t^2) x (hasDerivAt_pow 2 x)) using 1
  rw [log_pow]; norm_num; field_simp <;> ring

-- 349:4-41 claim SecondPrimitiveAmbiguity | Changing both constants gives the affine uncertainty Ax+B for every second primitive.
theorem p349_l04 (p : HasDerivAt F (G x) x) (A B : ℝ) :
    HasDerivAt (fun t => F t+A*t+B) (G x+A) x := by
  simpa using (p.add ((hasDerivAt_id' x).const_mul A)).add_const B

-- 349:42-43 open exercise exercise_5_7_7_a | Ei(x) and li(x) cannot agree modulo a constant; li(exp x) is the correct argument.
-- 349:42-43 counterexample UnequalIntegralRates | At exp(−1), the two derivatives have opposite signs.
theorem exercise_5_7_7_a_obstruction :
    let t := exp (-1)
    0 < t ∧ t < 1 ∧ exp t/t ≠ 1/log t := by
  dsimp; rw [log_exp]
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (by norm_num),ne_of_gt (by
    have : 0 < exp (exp (-1))/exp (-1) := by positivity
    norm_num; linarith)⟩

-- 349:42-43 correction LogarithmicExponentialChange | The corrected composition has the Ei derivative and hence differs by a constant on each interval.
theorem exercise_5_7_7_a_corrected (h : x ≠ 0) (p : HasDerivAt F (1/log (exp x)) (exp x)) :
    HasDerivAt (fun t => F (exp t)) (exp x/x) x := by
  convert! p.comp x (hasDerivAt_exp x) using 1; rw [log_exp]; ring

-- 349:44-45 exercise IntegralEvenPart | Half sum of Ei(x), Ei(−x) has the Chi derivative.
theorem exercise_5_7_7_b (h : x ≠ 0) (p : HasDerivAt F (exp x/x) x)
    (q : HasDerivAt F (exp (-x)/(-x)) (-x)) :
    HasDerivAt (fun t => (F t+F (-t))/2) (cosh x/x) x := by
  convert! (p.add (q.comp x (hasDerivAt_id' x).neg)).div_const 2 using 1
  rw [(example_5_2_14 x).2.1]; field_simp <;> ring

-- 349:46-47 exercise IntegralOddPart | Half difference gives Shi up to its constant.
theorem exercise_5_7_7_c (h : x ≠ 0) (p : HasDerivAt F (exp x/x) x)
    (q : HasDerivAt F (exp (-x)/(-x)) (-x)) :
    HasDerivAt (fun t => (F t-F (-t))/2) (sinh x/x) x := by
  convert! (p.sub (q.comp x (hasDerivAt_id' x).neg)).div_const 2 using 1
  rw [(example_5_2_14 x).1]; field_simp <;> ring

-- 349:48-48 exercise ImaginaryIntegralArgument | Local analytic Ei branch: resulting derivative is Ci′+i Si′, away from zero.
theorem exercise_5_7_7_d {E : ℂ → ℂ} {z : ℂ} (h : z ≠ 0)
    (p : HasDerivAt E (Complex.exp (z*Complex.I)/(z*Complex.I)) (z*Complex.I)) :
    HasDerivAt (fun t => E (t*Complex.I)) (Complex.cos z/z+Complex.I*(Complex.sin z/z)) z := by
  convert! p.comp z ((hasDerivAt_id' z).mul_const Complex.I) using 1
  rw [Complex.exp_mul_I]; field_simp [Complex.I_ne_zero] <;> ring

-- 349:49-49 exercise GaussianRotation | π/4 rotation turns the Gaussian derivative into C′+i S′, without a Fresnel scale factor.
theorem exercise_5_7_7_e {Φ : ℂ → ℂ} (z : ℂ) :
    let w := Complex.exp ((π:ℂ)/4*Complex.I)
    HasDerivAt Φ (Complex.exp (-((z/w)^2))) (z/w) →
    HasDerivAt (fun t => w*Φ (t/w)) (Complex.cos (z^2)+Complex.I*Complex.sin (z^2)) z := by
  intro w p
  have e : w^2 = Complex.I := by
    unfold w; rw [sq,← Complex.exp_add,show (π:ℂ)/4*Complex.I+π/4*Complex.I = π/2*Complex.I by ring]
    simp [Complex.exp_mul_I]
  have k : w ≠ 0 := Complex.exp_ne_zero _
  convert! (p.comp z ((hasDerivAt_id' z).div_const w)).const_mul w using 1
  rw [div_pow,e,show -(z^2/Complex.I) = z^2*Complex.I by
    rw [← neg_div,div_eq_iff Complex.I_ne_zero,mul_assoc,Complex.I_mul_I]; ring,Complex.exp_mul_I]
  field_simp <;> ring

-- 349:50-63 claim SeparableEquation | Pull back the y-primitive; use Proposition 1 on each interval to recover a single integration constant.
theorem p349_l50 (p : HasDerivAt F y (G x)) (q : HasDerivAt G (v/y) x) (h : y ≠ 0) :
    HasDerivAt (F ∘ G) v x := by convert! p.comp x q using 1; field_simp

-- 349:64-64 exercise SquaredUnknown | First integral (y²−2) exp(−1/(2x²)), including constant solutions. At zero the equation forces y²=2.
theorem exercise_5_7_8_a (p : HasDerivAt F v x) (h : x ≠ 0) :
    2*x^3*F x*v+F x^2 = 2 ↔
    HasDerivAt (fun t => (F t^2-2)*exp (-1/(2*t^2))) 0 x := by
  have d := ((hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_pow 2 x).const_mul 2) (by positivity)).exp
  have q := ((p.pow 2).sub_const 2).mul d
  have r : HasDerivAt (fun t => (F t^2-2)*exp (-1/(2*t^2)))
      ((2*x^3*F x*v+F x^2-2)*exp (-1/(2*x^2))/x^3) x := by
    convert! q using 1; norm_num; field_simp <;> ring
  constructor
  · intro e; simpa [e] using r
  intro e
  have k := r.unique e
  simpa [div_eq_zero_iff,h,exp_ne_zero,sub_eq_zero] using k

-- 349:65-67 exercise RadicalSeparated | y²/2−√(1+x²)−log|x|+log(1+√(1+x²)) is constant exactly along solutions.
theorem exercise_5_7_8_b (p : HasDerivAt F v x) (h : x ≠ 0) :
    x*F x*v = √(1+x^2) ↔
    HasDerivAt (fun t => F t^2/2-√(1+t^2)-log |t|+log (1+√(1+t^2))) 0 x := by
  have d := ((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)
  have r : HasDerivAt (fun t => F t^2/2-√(1+t^2)-log |t|+log (1+√(1+t^2)))
      ((x*F x*v-√(1+x^2))/x) x := by
    convert! ((((p.pow 2).div_const 2).sub d).sub (example_5_1_11 x h)).add
      ((d.const_add 1).log (by positivity)) using 1
    norm_num; field_simp <;> ring_nf; rw [sq_sqrt (by positivity : 0 ≤ 1+x^2)]; linear_combination -√(1+x^2)*(sq_sqrt (by positivity : 0 ≤ 1+x^2))
  constructor
  · intro e; simpa [e] using r
  intro e; simpa [div_eq_zero_iff,h,sub_eq_zero] using r.unique e

-- 350:4-4 exercise AddedVariable | u=y+x gives tan(u/2)=x+C; separately u constant with cos u=−1.
theorem exercise_5_7_8_c (x C : ℝ) :
    HasDerivAt (fun t => 2*arctan (t+C)-t) (cos (2*arctan (x+C))) x ∧
    ∀ u : ℝ, cos u = -1 → HasDerivAt (fun t => u-t) (cos u) x := by
  have d := hasDerivAt_id' x
  refine ⟨?_,fun u e => by simpa [e] using d.const_sub u⟩
  convert! (((example_5_2_11 _).comp x (d.add_const C)).const_mul 2).sub d using 1
  rw [cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity)]; ring

-- 350:5-6 exercise AsymptoticAngle | tan y=C−2/x; C=0 and the principal branch give the required decay. Constant cos y=0 solutions are separate.
theorem exercise_5_7_8_d (C : ℝ) :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t => arctan (C-2/t))
      ((1+cos (2*arctan (C-2/x)))/x^2) x) ∧
    Tendsto (fun t : ℝ => arctan (0-2/t)) atTop (𝓝 0) ∧
    ∀ u : ℝ, cos u = 0 → ∀ x : ℝ, x^2*0-cos (2*u)=1 := by
  refine ⟨?_,?_,?_⟩
  · intro x h
    convert! (example_5_2_11 _).comp x
      (((hasDerivAt_const x (2:ℝ)).div (hasDerivAt_id' x) h).const_sub C) using 1
    simp only [Pi.div_apply]; rw [cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity)]; field_simp <;> ring
  · simpa [Function.comp_def] using (continuous_arctan.tendsto 0).comp
      (show Tendsto (fun t : ℝ => 0-2/t) atTop (𝓝 0) by
        simpa using (tendsto_const_nhds (x := (0:ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id :
          Tendsto (fun t : ℝ => 2/t) atTop (𝓝 0)))
  intro u h x; rw [cos_two_mul,h]; ring

-- 350:7-9 exercise WeightedSineIntegral | The free constant is recovered by integrating y′=x Si(x) on x≠0.
theorem exercise_5_7_8_e (h : x ≠ 0) (p : HasDerivAt F (sin x/x) x) :
    HasDerivAt (fun t => (t^2*F t+t*cos t-sin t)/2) (x*F x) x := by
  convert! ((((hasDerivAt_pow 2 x).mul p).add ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).sub
    (hasDerivAt_sin x)).div_const 2 using 1
  norm_num; field_simp <;> ring

def shiftedFresnel (S C : ℝ → ℝ) (x : ℝ) := cos (1/4)*S x-sin (1/4)*C x

-- 350:10-12 exercise WeightedFresnel | On cos x≠0 integrate by parts and complete both squares in sin(x) cos(x²).
theorem exercise_5_7_8_f (S C : ℝ → ℝ) (p : ∀ x, HasDerivAt S (sin (x^2)) x)
    (q : ∀ x, HasDerivAt C (cos (x^2)) x) (x : ℝ) (h : cos x ≠ 0) :
    HasDerivAt (fun t => sin t*C t-(shiftedFresnel S C (t+1/2)-shiftedFresnel S C (t-1/2))/2)
      (cos x*C x) x ∧ cos x*C x/cos x = C x := by
  have r (z : ℝ) : HasDerivAt (shiftedFresnel S C) (sin (z^2-1/4)) z := by
    convert! ((p z).const_mul (cos (1/4))).sub ((q z).const_mul (sin (1/4))) using 1
    rw [sin_sub]; ring
  have d := hasDerivAt_id' x
  refine ⟨?_,by field_simp⟩
  convert! ((hasDerivAt_sin x).mul (q x)).sub
    (((r _ |>.comp x (d.add_const (1/2))).sub (r _ |>.comp x (d.sub_const (1/2)))).div_const 2) using 1
  rw [show (x+1/2)^2-1/4 = x^2+x by ring,show (x-1/2)^2-1/4 = x^2-x by ring,sin_add,sin_sub]
  ring

abbrev ExponentialIntegralPrimitive := @exercise_5_7_6_a
abbrev SineIntegralPrimitive := @exercise_5_7_6_b
abbrev CosineIntegralPrimitive := @exercise_5_7_6_c
abbrev HyperbolicSineIntegralPrimitive := @exercise_5_7_6_d
abbrev HyperbolicCosineIntegralPrimitive := @exercise_5_7_6_e
abbrev FresnelSinePrimitive := @exercise_5_7_6_f
abbrev FresnelCosinePrimitive := @exercise_5_7_6_g
abbrev GaussianPrimitive := @exercise_5_7_6_h
abbrev LogarithmicIntegralPrimitive := @exercise_5_7_6_i
abbrev SecondPrimitiveAmbiguity := @p349_l04
abbrev UnequalIntegralRates := @exercise_5_7_7_a_obstruction
abbrev LogarithmicExponentialChange := @exercise_5_7_7_a_corrected
abbrev IntegralEvenPart := @exercise_5_7_7_b
abbrev IntegralOddPart := @exercise_5_7_7_c
abbrev ImaginaryIntegralArgument := @exercise_5_7_7_d
abbrev GaussianRotation := @exercise_5_7_7_e
abbrev SeparableEquation := @p349_l50
abbrev SquaredUnknown := @exercise_5_7_8_a
abbrev RadicalSeparated := @exercise_5_7_8_b
abbrev AddedVariable := @exercise_5_7_8_c
abbrev AsymptoticAngle := @exercise_5_7_8_d
abbrev WeightedSineIntegral := @exercise_5_7_8_e
abbrev WeightedFresnel := @exercise_5_7_8_f

end
end Zorich.MathematicalAnalysis1.Chapter05
