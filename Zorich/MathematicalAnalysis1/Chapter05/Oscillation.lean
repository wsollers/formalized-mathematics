import Zorich.MathematicalAnalysis1.Chapter05.Laws

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Filter Topology
variable {m k ω α a b t : ℝ} {x v : ℝ → ℝ}

-- 319:28-320:7 definition SpringLaw | (5.156–157, 163) Time derivatives are certified separately; setting damping zero gives the original equation.
def p319_l28 (m k α : ℝ) (x v : ℝ → ℝ) :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v ((-α*v t-k*x t)/m) t

-- 320:8-42 claim CharacteristicPair | (5.158) The two imaginary rates square to the negative stiffness ratio.
theorem p320_l08 (hm : 0 < m) (hk : 0 < k) :
    let z : ℂ := Complex.I*↑(√(k/m))
    z^2+↑(k/m) = 0 ∧ (-z)^2+↑(k/m) = 0 := by
  dsimp
  rw [neg_sq,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]; simp

-- 320:43-69 definition HarmonicWave | (5.159) Arbitrary linear combination of the two real modes.
def p320_l43 (ω a b t : ℝ) := a*cos (ω*t)+b*sin (ω*t)

def waveRate (ω a b t : ℝ) := -a*ω*sin (ω*t)+b*ω*cos (ω*t)

lemma waveDerivatives (ω a b t : ℝ) :
    HasDerivAt (p320_l43 ω a b) (waveRate ω a b t) t ∧
    HasDerivAt (waveRate ω a b) (-ω^2*p320_l43 ω a b t) t := by
  have d := (hasDerivAt_id' t).const_mul ω
  constructor
  · convert! (d.cos.const_mul a).add (d.sin.const_mul b) using 1; unfold waveRate; ring
  convert! (d.sin.const_mul (-a*ω)).add (d.cos.const_mul (b*ω)) using 1; unfold p320_l43; ring

-- 320:70-105 claim HarmonicInitialValues | (5.160) Explicit initial-value solution for m,k positive.
theorem p320_l70 (hm : 0 < m) (hk : 0 < k) (a b : ℝ) :
    let w := √(k/m)
    p319_l28 m k 0 (p320_l43 w a (b/w)) (waveRate w a (b/w)) ∧
    p320_l43 w a (b/w) 0 = a ∧ waveRate w a (b/w) 0 = b := by
  intro w
  have e : w^2 = k/m := sq_sqrt (by positivity)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨?_,by simp [p320_l43],by simp [waveRate,hw.ne']⟩
  intro t
  have h := waveDerivatives w a (b/w) t
  refine ⟨h.1,?_⟩; convert! h.2 using 1; rw [e]; ring

-- 321:4-28 open claim p321_l04 | (5.161) Principal arcsine loses the initial cosine sign for negative velocity, and zero amplitude needs no phase.
-- 321:4-28 counterexample NegativeInitialVelocity | Unit frequency, a=0,b=−1: arcsine selects the opposite velocity.
theorem p321_l04_obstruction : arcsin (0/√(0^2+(-1)^2)) = 0 ∧
    p320_l43 1 0 (-1) (π/2) ≠ sin (π/2+0) := by norm_num [p320_l43]

-- 321:4-28 correction HarmonicPhase | Use the full angle of b+ia and its norm, valid also at zero amplitude.
theorem p321_l04_corrected (ω a b t : ℝ) :
    let z : ℂ := ⟨b,a⟩
    p320_l43 ω a b t = ‖z‖*sin (ω*t+z.arg) := by
  intro z
  have h : ‖z‖*cos z.arg = b := Complex.norm_mul_cos_arg z
  have k : ‖z‖*sin z.arg = a := Complex.norm_mul_sin_arg z
  rw [sin_add]; unfold p320_l43
  linear_combination -sin (ω*t)*h - cos (ω*t)*k

-- 321:29-42 claim HarmonicPeriod | Period 2π/ω and reciprocal frequency, including stationary data.
theorem p321_l29 (h : 0 < ω) (a b : ℝ) :
    Function.Periodic (p320_l43 ω a b) (2*π/ω) ∧ (2*π/ω)⁻¹ = ω/(2*π) := by
  refine ⟨fun t => ?_,by rw [inv_div]⟩
  unfold p320_l43
  rw [mul_add,mul_div_cancel₀ _ h.ne',cos_add_two_pi,sin_add_two_pi]

-- 321:43-68 claim DistinctRealModes | (5.162) Coefficients for two distinct real characteristic roots.
theorem p321_l43 (p q a b : ℝ) (h : p ≠ q) :
    ∃! c : ℝ × ℝ, c.1+c.2 = a ∧ p*c.1+q*c.2 = b := by
  have k := sub_ne_zero.mpr h
  refine ⟨((b-q*a)/(p-q),a-(b-q*a)/(p-q)),⟨by simp,by dsimp; field_simp; ring⟩,?_⟩
  rintro ⟨u,v⟩ ⟨e,l⟩
  dsimp at *
  have m : u = (b-q*a)/(p-q) := (eq_div_iff k).mpr (by nlinarith [congrArg (q * ·) e])
  ext <;> simp [← m] <;> linarith

-- 321:69-74 open claim p321_l69 | Negative stiffness gives instability, but not every nonzero initial state escapes: the decaying mode is stable forward in time.
-- 321:69-74 counterexample StableMode | m=1,k=−1, nonzero initial displacement and velocity, yet the orbit tends to the origin.
theorem p321_l69_obstruction : p319_l28 1 (-1) 0 (fun t => exp (-t)) (fun t => -exp (-t)) ∧
    exp (-0) ≠ 0 ∧ Tendsto (fun t => exp (-t)) atTop (𝓝 0) := by
  refine ⟨?_,exp_ne_zero _,tendsto_exp_atBot.comp tendsto_neg_atTop_atBot⟩
  intro t
  have d := (hasDerivAt_id' t).neg.exp
  exact ⟨by simpa using d,by simpa [Pi.neg_def] using d.neg⟩

-- 321:69-74 correction GrowingMode | There are also solutions with arbitrarily small positive initial data diverging forward.
theorem p321_l69_corrected (h : 0 < a) :
    p319_l28 1 (-1) 0 (fun t => a*exp t) (fun t => a*exp t) ∧
    Tendsto (fun t => a*exp t) atTop atTop := by
  exact ⟨fun t => ⟨(hasDerivAt_exp t).const_mul a,by simpa using (hasDerivAt_exp t).const_mul a⟩,
    tendsto_exp_atTop.const_mul_atTop h⟩

-- 321:75-322:33 claim DampedCharacteristic | (5.163) Characteristic equation after completing the square, including the repeated-root case.
theorem p321_l75 (p q z : ℂ) : z^2+p*z+q = 0 ↔ (z+p/2)^2 = p^2/4-q := by
  constructor <;> intro h <;> linear_combination h

-- 322:34-76 claim DampedMotion | (5.164–165) Under-damped family with positive frequency, arbitrary decay and initial displacement and velocity.
theorem p322_l34 (d ω a b : ℝ) (hw : 0 < ω) :
    let c := (b+d*a)/ω
    let X := fun t => exp (-d*t)*p320_l43 ω a c t
    let V := fun t => exp (-d*t)*(waveRate ω a c t-d*p320_l43 ω a c t)
    p319_l28 1 (ω^2+d^2) (2*d) X V ∧ X 0 = a ∧ V 0 = b := by
  intro c X V
  refine ⟨?_,by simp [X,p320_l43],by simp [V,p320_l43,waveRate,c,hw.ne']⟩
  intro t
  have h := waveDerivatives ω a c t
  have e := ((hasDerivAt_id' t).const_mul (-d)).exp
  constructor
  · convert! e.mul h.1 using 1; unfold V; ring
  convert! e.mul (h.2.sub (h.1.const_mul d)) using 1; unfold V X; simp only [Pi.sub_apply]; ring

-- 322:77-323:8 claim DampedEnvelope | The envelope tends to zero for positive decay. Its angular frequency depends only on the two normalized ratios.
theorem p322_l77 (hm : 0 < m) (ha : 0 < α) (h : α^2 < 4*m*k) :
    Tendsto (fun t => exp (-α/(2*m)*t)) atTop (𝓝 0) ∧
    (√(4*m*k-α^2)/(2*m))^2 = k/m-(α/(2*m))^2 := by
  constructor
  · exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -α/(2*m) < 0 from div_neg_of_neg_of_pos (neg_neg_of_pos ha) (by positivity)))
  rw [div_pow,sq_sqrt (sub_nonneg.mpr h.le)]; field_simp; ring

def energy (m k : ℝ) (x v : ℝ → ℝ) (t : ℝ) := (m*(v t)^2+k*(x t)^2)/2

-- 325:38-41 exercise FrictionLoss | Power lost equals damping times squared speed; nonincrease allows a stationary equilibrium.
theorem exercise_5_6_5_d (hm : 0 < m) (h : p319_l28 m k α x v) (t : ℝ) :
    HasDerivAt (energy m k x v) (-α*(v t)^2) t ∧
    (0 < α → deriv (energy m k x v) t ≤ 0) := by
  have d : HasDerivAt (energy m k x v) (-α*(v t)^2) t := by
    convert! ((((h t).2.pow 2).const_mul m).add (((h t).1.pow 2).const_mul k)).div_const 2 using 1
    norm_num; field_simp; ring
  exact ⟨d,fun p => by rw [d.deriv]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)⟩

-- 325:23-34 open exercise exercise_5_6_5_a | Displayed potential term uses m while the accompanying definition uses k. Conservation with m fails for unequal coefficients.
-- 325:23-34 counterexample WrongSpringEnergy | Unit mass and stiffness four: compare the two quarter-cycle energies for cos(2t).
theorem exercise_5_6_5_a_obstruction :
    p319_l28 1 4 0 (p320_l43 2 1 0) (waveRate 2 1 0) ∧
    energy 1 1 (p320_l43 2 1 0) (waveRate 2 1 0) 0 ≠
      energy 1 1 (p320_l43 2 1 0) (waveRate 2 1 0) (π/4) := by
  constructor
  · simpa [show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] using (p320_l70 (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<4) 1 0).1
  norm_num [energy,p320_l43,waveRate,show 2*(π/4) = π/2 by ring]

-- 325:23-34 correction SpringEnergy | Correct potential kx²/2 gives conservation.
theorem exercise_5_6_5_a_corrected (hm : 0 < m) (h : p319_l28 m k 0 x v) (t s : ℝ) :
    energy m k x v t = energy m k x v s :=
  invariant _ (fun r => by simpa using (exercise_5_6_5_d hm h r).1) t s

-- 325:35-35 exercise RestSolution | Positive definite energy and zero initial data force rest.
theorem exercise_5_6_5_b (hm : 0 < m) (hk : 0 < k) (h : p319_l28 m k 0 x v)
    (e : x 0 = 0) (l : v 0 = 0) (t : ℝ) : x t = 0 ∧ v t = 0 := by
  have u := exercise_5_6_5_a_corrected hm h t 0
  simp [energy,e,l] at u
  constructor <;> by_contra r
  · nlinarith [mul_pos hk (sq_pos_of_ne_zero r),mul_nonneg hm.le (sq_nonneg (v t))]
  nlinarith [mul_pos hm (sq_pos_of_ne_zero r),mul_nonneg hk.le (sq_nonneg (x t))]

-- 325:36-37 exercise OscillatorIVP | Uniqueness by applying the zero-data argument to the difference.
theorem exercise_5_6_5_c (hm : 0 < m) (hk : 0 < k) (a b : ℝ) :
    ∃! s : (ℝ → ℝ) × (ℝ → ℝ), p319_l28 m k 0 s.1 s.2 ∧ s.1 0 = a ∧ s.2 0 = b := by
  let w := √(k/m)
  let X := p320_l43 w a (b/w)
  let V := waveRate w a (b/w)
  have e : p319_l28 m k 0 X V ∧ X 0 = a ∧ V 0 = b := p320_l70 hm hk a b
  refine ⟨(X,V),e,?_⟩
  rintro ⟨x,v⟩ ⟨h,i,j⟩
  have k' : p319_l28 m k 0 (x-X) (v-V) := by
    intro t
    refine ⟨(h t).1.sub (e.1 t).1,?_⟩
    convert! (h t).2.sub (e.1 t).2 using 1; simp; ring
  change x 0 = a at i
  change v 0 = b at j
  have d := exercise_5_6_5_b hm hk k' (by simp [i,e.2.1]) (by simp [j,e.2.2])
  exact Prod.ext (funext fun t => sub_eq_zero.mp (d t).1) (funext fun t => sub_eq_zero.mp (d t).2)

abbrev SpringLaw := @p319_l28
abbrev CharacteristicPair := @p320_l08
abbrev HarmonicWave := @p320_l43
abbrev HarmonicInitialValues := @p320_l70
abbrev NegativeInitialVelocity := @p321_l04_obstruction
abbrev HarmonicPhase := @p321_l04_corrected
abbrev HarmonicPeriod := @p321_l29
abbrev DistinctRealModes := @p321_l43
abbrev StableMode := @p321_l69_obstruction
abbrev GrowingMode := @p321_l69_corrected
abbrev DampedCharacteristic := @p321_l75
abbrev DampedMotion := @p322_l34
abbrev DampedEnvelope := @p322_l77
abbrev FrictionLoss := @exercise_5_6_5_d
abbrev WrongSpringEnergy := @exercise_5_6_5_a_obstruction
abbrev SpringEnergy := @exercise_5_6_5_a_corrected
abbrev RestSolution := @exercise_5_6_5_b
abbrev OscillatorIVP := @exercise_5_6_5_c

end
end Zorich.MathematicalAnalysis1.Chapter05
