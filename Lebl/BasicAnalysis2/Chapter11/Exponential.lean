import Lebl.BasicAnalysis2.Chapter11.Differentiation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Arsinh

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Complex Lebl.BasicAnalysis1.Chapter05
open scoped Real Topology ComplexConjugate

theorem p163_l08 (z : ℂ) : HasSum (fun k : ℕ => z^k/k.factorial) (exp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z
abbrev ExponentialSeries := p163_l08 -- 163:8-16 The exponential is the everywhere convergent factorial series.
theorem p163_l17 (x : ℝ) : AnalyticOnNhd ℂ exp univ ∧ exp 0 = 1 ∧ exp x = Real.exp x ∧
    HasDerivAt (fun y : ℝ => exp y) (exp x) x :=
  ⟨fun _ _ => analyticAt_id.cexp,exp_zero,(ofReal_exp x).symm,(hasDerivAt_exp x).comp_ofReal⟩
abbrev RealExponentialRestriction := p163_l17 -- 163:16-30 Entire extension, initial condition and differential equation on the real line.
theorem p163_l31 (z : ℂ) : (exp z).re = Real.exp z.re * Real.cos z.im ∧
    (exp z).im = Real.exp z.re * Real.sin z.im := ⟨exp_re z,exp_im z⟩
abbrev ExponentialSurfaces := p163_l31 -- 163:31-41 Horizontal exponential scaling and vertical oscillation.

theorem proposition_11_4_1 (z w : ℂ) : exp (z+w) = exp z*exp w := exp_add ..
abbrev ExponentialAddition := proposition_11_4_1 -- 164:3-9 Addition in the exponent becomes multiplication.
theorem p164_l10 (z : ℂ) (n : ℤ) : exp z ≠ 0 ∧ exp (-z) = (exp z)⁻¹ ∧
    exp z ^ n = exp (n*z) := ⟨exp_ne_zero z,exp_neg z,(exp_int_mul z n).symm⟩
abbrev IntegerExponentialPowers := p164_l10 -- 164:10-14 Nonvanishing, reciprocal and integer powers.
theorem p164_l15 (a z : ℂ) : HasSum (fun n : ℕ => exp a/n.factorial*(z-a)^n) (exp z) := by
  convert! (p163_l08 (z-a)).mul_left (exp a) using 1
  · funext; ring
  · rw [← exp_add,add_sub_cancel]
abbrev ShiftedExponentialSeries := p164_l15 -- 164:15-22 The factorial series at an arbitrary complex center.
theorem p164_l28 (z : ℂ) : cos z = (exp (I*z)+exp (-I*z))/2 ∧
    sin z = (exp (I*z)-exp (-I*z))/(2*I) := by
  simp only [cos,sin,mul_comm I z,neg_mul,← mul_neg,← neg_mul]
  constructor
  · ring
  · field_simp [I_ne_zero]; linear_combination (exp (-(z*I))-exp (z*I))*I_sq
abbrev TrigFromExponentials := p164_l28 -- 164:25-34 Complex sine and cosine as combinations of opposite phases.

theorem proposition_11_4_2_i (z : ℂ) : exp (I*z) = cos z+I*sin z := by
  rw [mul_comm I,exp_mul_I,mul_comm I]
abbrev EulerFormula := proposition_11_4_2_i -- 164:37-40 Euler's identity for complex arguments.
theorem proposition_11_4_2_ii : cos 0 = 1 ∧ sin 0 = 0 := ⟨cos_zero,sin_zero⟩
abbrev InitialTrigValues := proposition_11_4_2_ii -- 164:41-41 Values at zero.
theorem proposition_11_4_2_iii (z : ℂ) : cos (-z) = cos z ∧ sin (-z) = -sin z := ⟨cos_neg z,sin_neg z⟩
abbrev TrigParity := proposition_11_4_2_iii -- 164:42-44 Even cosine and odd sine.
theorem proposition_11_4_2_iv (z : ℂ) :
    HasSum (fun n : ℕ => (-1)^n*z^(2*n)/(2*n).factorial) (cos z) ∧
    HasSum (fun n : ℕ => (-1)^n*z^(2*n+1)/(2*n+1).factorial) (sin z) :=
  ⟨hasSum_cos z,hasSum_sin z⟩
abbrev TrigPowerSeries := proposition_11_4_2_iv -- 164:45-57 Alternating even and odd factorial series.
def phase (x : ℝ) := exp ((x : ℂ)*I)
theorem proposition_11_4_2_v (x : ℝ) : (phase x).re = Real.cos x ∧ (phase x).im = Real.sin x ∧
    cos x = Real.cos x ∧ sin x = Real.sin x := by simp [phase,exp_re,exp_im]
abbrev UnitPhaseComponents := proposition_11_4_2_v -- 165:3-6 Sine and cosine are real on real arguments and recover the unit phase.
theorem proposition_11_4_2_vi (z : ℂ) : cos z^2+sin z^2 = 1 := by rw [add_comm,sin_sq_add_cos_sq]
abbrev ComplexPythagoras := proposition_11_4_2_vi -- 165:7-8 The quadratic identity holds over the complex field.
theorem proposition_11_4_2_vii (x : ℝ) : |Real.sin x| ≤ 1 ∧ |Real.cos x| ≤ 1 :=
  ⟨Real.abs_sin_le_one _,Real.abs_cos_le_one _⟩
abbrev RealTrigBounds := proposition_11_4_2_vii -- 165:9-21 Unit bounds on the real axis.
theorem proposition_11_4_2_viii (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x ∧
    HasDerivAt Real.sin (Real.cos x) x := ⟨Real.hasDerivAt_cos _,Real.hasDerivAt_sin _⟩
abbrev RealTrigDerivatives := proposition_11_4_2_viii -- 165:22-35 Real derivatives of cosine and sine.
theorem proposition_11_4_2_ix {x : ℝ} (h : 0 ≤ x) : Real.sin x ≤ x := Real.sin_le h
abbrev SineBelowDiagonal := @proposition_11_4_2_ix -- 165:36-37 Sine lies below the identity on the positive axis.
theorem proposition_11_4_2_x :
    IsLeast {x : ℝ | 0 < x ∧ Real.cos x = 0} (π/2) ∧
    π = 2*sInf {x : ℝ | 0 < x ∧ Real.cos x = 0} := by
  have t : IsLeast {x : ℝ | 0 < x ∧ Real.cos x = 0} (π/2) :=
    ⟨⟨Real.pi_div_two_pos,Real.cos_pi_div_two⟩,fun x hx => le_of_not_gt fun e =>
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],e⟩).ne' hx.2⟩
  exact ⟨t,by rw [t.csInf_eq]; ring⟩
abbrev PiFromCosineZero := proposition_11_4_2_x -- 165:38-39 Twice the first positive cosine zero.
theorem proposition_11_4_2_xi : exp (2*π*I) = 1 ∧ Function.Periodic exp (2*π*I) :=
  ⟨exp_two_pi_mul_I,exp_periodic⟩
abbrev ImaginaryPeriod := proposition_11_4_2_xi -- 165:40-43 Translation by a full imaginary period.

theorem proposition_11_4_2_xii : Function.Periodic sin (2*π) ∧ Function.Periodic cos (2*π) ∧
    ∀ t : ℝ, 0 < t → (Function.Periodic sin (t : ℂ) ∨ Function.Periodic cos (t : ℂ)) → 2*π ≤ t := by
  refine ⟨sin_periodic,cos_periodic,fun t p h => ?_⟩
  have k : Real.cos t = 1 := by
    apply ofReal_injective
    rw [ofReal_cos,ofReal_one]
    rcases h with h|h
    · simpa [add_comm (π/2 : ℂ),sin_add_pi_div_two] using h (π/2)
    · simpa using h 0
  obtain ⟨n,rfl⟩ := (Real.cos_eq_one_iff _).mp k
  have e : (0 : ℝ) < n := pos_of_mul_pos_left p (by positivity)
  have l : 1 ≤ n := by
    have : 0 < n := by exact_mod_cast e
    omega
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast l)
abbrev LeastPositiveTrigPeriods := proposition_11_4_2_xii -- 165:44-48 Both periods are individually minimal among positive real periods.

theorem phaseNorm (x : ℝ) : ‖phase x‖ = 1 := by simp [phase]
theorem phaseAdd (x y : ℝ) : phase (x+y) = phase x*phase y := by simp [phase,add_mul,exp_add]
theorem proposition_11_4_2_xiii : BijOn phase (Ico 0 (2*π)) {z | ‖z‖ = 1} := by
  refine ⟨fun x _ => phaseNorm x,fun x hx y hy h =>
    Circle.exp_injOn_Ico (by linarith : 2*π-0 ≤ 2*π) hx hy (Subtype.ext h),?_⟩
  intro z hz
  have p : phase z.arg = z := by
    simpa [phase,show ‖z‖ = 1 from hz] using norm_mul_exp_arg_mul_I z
  by_cases k : 0 ≤ z.arg
  · exact ⟨z.arg,⟨k,by linarith [arg_le_pi z,Real.pi_pos]⟩,p⟩
  exact ⟨z.arg+2*π,⟨by linarith [neg_pi_lt_arg z,Real.pi_pos],by linarith⟩,by
    rw [phaseAdd,p]; simp [phase,exp_two_pi_mul_I]⟩
abbrev OneTurnBijection := proposition_11_4_2_xiii -- 165:49-49 The half-open angular period parametrizes the unit circle once.

theorem p165_l53 (z : ℂ) (x : ℝ) : conj (exp z) = exp (conj z) ∧
    conj (phase x) = phase (-x) ∧ ‖phase x‖ = 1 := by
  simp [phase,← exp_conj]
abbrev ReflectedExponential := p165_l53 -- 165:50-71 Conjugation reverses unit phases and commutes with exponentiation.
theorem p166_l17 : Monotone (fun x => x-Real.sin x) := by
  apply monotone_of_deriv_nonneg (by fun_prop)
  intro x
  rw [((hasDerivAt_id' x).fun_sub (Real.hasDerivAt_sin x)).deriv]
  exact sub_nonneg.mpr (Real.cos_le_one x)
abbrev SineDeficitMonotone := p166_l17 -- 166:16-31 The derivative of the sine deficit is nonnegative.
theorem p166_l32 {a y : ℝ} (h : 0 < a) (l : a < y)
    (k : ∀ t ∈ Ico (0 : ℝ) y, 0 < Real.cos t) :
    StrictMonoOn Real.sin (Icc 0 y) ∧ 0 < Real.sin a ∧ y ≤ 2/Real.sin a+a := by
  have m : StrictMonoOn Real.sin (Icc 0 y) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) Real.continuous_sin.continuousOn
      (fun t ht => by rw [interior_Icc] at ht; rw [Real.deriv_sin]; exact k _ ⟨ht.1.le,ht.2⟩)
  have b := m (left_mem_Icc.mpr (h.trans l).le) ⟨h.le,l.le⟩ h
  rw [Real.sin_zero] at b
  obtain ⟨c,q,e⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) l
    Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos _)
  rw [eq_div_iff (by linarith : y-a ≠ 0)] at e
  have s := m ⟨h.le,l.le⟩ ⟨(h.trans q.1).le,q.2.le⟩ q.1
  refine ⟨m,b,?_⟩
  rw [← sub_le_iff_le_add,le_div_iff₀ b]
  nlinarith [Real.cos_le_one a,Real.neg_one_le_cos y]
abbrev PositiveCosineIntervalBound := @p166_l32 -- 166:32-43 Positive cosine forces strict sine growth and bounds the interval via the mean value theorem.
theorem p166_l44 : phase (π/2) = I ∧ phase π = -1 ∧ phase (2*π) = 1 := by
  simp [phase,exp_pi_div_two_mul_I,exp_pi_mul_I,exp_two_pi_mul_I]
abbrev QuarterAndHalfTurns := p166_l44 -- 166:44-53 Quarter, half and full turns.
theorem p166_l54 (z : ℂ) (q : z^4 = 1) (a : 0 ≤ z.re) (b : 0 < z.im) : z = I := by
  have w : (z-1)*(z+1)*(z-I)*(z+I) = 0 := by
    linear_combination q - (z^2-1)*I_sq
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at w
  rcases w with ((e|e)|e)|e <;> subst z <;> norm_num at *
abbrev UpperQuadrantFourthRoot := p166_l54 -- 166:54-167:6 Of the fourth roots only i has positive imaginary and nonnegative real part.

def p167_l20 (f : ℝ → ℂ) (a b : ℝ) := area (fun t => ‖deriv f t‖) a b
abbrev ComplexArcLength := p167_l20 -- 167:20-29 Length of a smooth complex path by integration of speed.
theorem p167_l30 (x : ℝ) : HasDerivAt phase (I*phase x) x := by
  unfold phase; simpa [mul_comm] using! ((hasDerivAt_id' x).ofReal_comp.mul_const I).cexp
abbrev CircleVelocity := p167_l30 -- 167:30-31 The tangent is the phase rotated by a quarter turn.
theorem p167_l43 (a b : ℝ) (e : a ≤ b) : ComplexArcLength phase a b = b-a := by
  simp only [ComplexArcLength,p167_l20,(p167_l30 _).deriv,norm_mul,norm_I,phaseNorm,one_mul]
  simpa using (example_5_1_11 e 1).2
abbrev CircleUnitSpeed := p167_l43 -- 167:30-45 Elapsed angle equals arclength; a full turn has length two pi.
theorem p167_l46 (z : ℂ) : z = ‖z‖*phase z.arg ∧ phase (z.arg+2*π) = phase z.arg :=
  ⟨(norm_mul_exp_arg_mul_I z).symm,by rw [phaseAdd,p166_l44.2.2,mul_one]⟩
abbrev PolarRepresentation := p167_l46 -- 167:46-49 Polar representation with nonnegative radius and nonunique argument.
theorem p167_l50 (r s t u : ℝ) (n : ℕ) :
    ((r : ℂ)*phase t)^n = (r : ℂ)^n*phase (n*t) ∧
    (r : ℂ)*phase t*(s*phase u) = (r : ℂ)*s*phase (t+u) := by
  rw [mul_pow,phaseAdd]; unfold phase; push_cast; rw [mul_assoc (n : ℂ),exp_nat_mul]; constructor <;> ring
abbrev PolarProducts := p167_l50 -- 167:50-54 Add angles on multiplication and multiply the angle for integral powers.

end Lebl.BasicAnalysis2.Chapter11
