import Zorich.MathematicalAnalysis1.Chapter05.Primitives

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set
variable {a b c x t u p q : ℝ} {k : ℕ} {F : ℝ → ℝ}

-- 334:19-48 counterexample LostOscillatoryFactor | For a=1, b=0 the displayed intermediate expression would be constant; for b=0 the imaginary part must vanish too.
theorem p334_l19_obstruction : ¬ HasDerivAt (fun _ : ℝ => (1:ℝ)) (exp 0) 0 ∧
    sin (π/2) ≠ sin (0*(π/2)) := by
  constructor
  · intro h; simpa using h.unique (hasDerivAt_const 0 1)
  simp

-- 335:35-81 open claim p335_l35 | (5.173) Group complex partial fractions over ℝ into distinct linear and irreducible quadratic powers with unique real coefficients, allowing a leading scalar.
-- 336:4-14 claim LinearPowerPrimitive | (5.174) Separate the simple pole from orders k+2.
theorem p336_l04 (h : x-a ≠ 0) (k : ℕ) :
    HasDerivAt (fun t => log |t-a|) (1/(x-a)) x ∧
    HasDerivAt (fun t => -1/((k+1:ℝ)*(t-a)^(k+1))) (1/(x-a)^(k+2)) x := by
  have d := (hasDerivAt_id' x).sub_const a
  refine ⟨example_5_2_6 d h,?_⟩
  convert! (hasDerivAt_const x (-1:ℝ)).div ((d.pow (k+1)).const_mul (k+1:ℝ))
    (mul_ne_zero (by positivity) (pow_ne_zero _ h)) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,Pi.mul_apply,Pi.pow_apply]; field_simp <;> ring

-- 336:15-35 claim TranslateQuadratic | Complete the square and translate the numerator simultaneously.
theorem p336_l15 (b c p q x : ℝ) (k : ℕ) (h : ∀ z, z^2+p*z+q ≠ 0) :
    0 < q-p^2/4 ∧ (b*x+c)/(x^2+p*x+q)^k =
      (b*(x+p/2)+(c-b*p/2))/((x+p/2)^2+(q-p^2/4))^k := by
  constructor
  · by_contra! e
    apply h (√(p^2/4-q)-p/2)
    nlinarith [sq_sqrt (show 0 ≤ p^2/4-q by linarith)]
  congr 1 <;> ring_nf

-- 336:36-50 claim QuadraticNumeratorPrimitive | (5.175) The odd numerator uses the linear pole formulas and the chain rule.
theorem p336_l36 (h : x^2+a^2 ≠ 0) (k : ℕ) :
    HasDerivAt (fun t => log |t^2+a^2|/2) (x/(x^2+a^2)) x ∧
    HasDerivAt (fun t => -1/((k+1:ℝ)*(t^2+a^2)^(k+1))/2) (x/(x^2+a^2)^(k+2)) x := by
  have d := (hasDerivAt_pow 2 x).add_const (a^2)
  have e := p336_l04 (x := x^2+a^2) (a := 0) (by simpa) k
  simp only [sub_zero] at e
  constructor
  · convert! (e.1.comp x d).div_const 2 using 1; norm_num; ring
  convert! (e.2.comp x d).div_const 2 using 1; norm_num; ring

-- 336:51-81 claim QuadraticReduction | (5.176–177) Inductive step for reciprocal powers, k positive and a nonzero.
theorem p336_l51 (hk : 0 < k) (ha : a ≠ 0) (d : HasDerivAt F (1/(x^2+a^2)^k) x) :
    HasDerivAt (fun t => (t/(t^2+a^2)^k+(2*k-1:ℝ)*F t)/(2*k*a^2))
      (1/(x^2+a^2)^(k+1)) x := by
  have p : 0 < x^2+a^2 := by positivity
  have q : (0:ℝ) < k := by exact_mod_cast hk
  have y := (hasDerivAt_pow 2 x).add_const (a^2)
  convert! (((hasDerivAt_id' x).div (y.pow k) (pow_ne_zero _ p.ne')).add
    (d.const_mul (2*k-1:ℝ))).div_const (2*k*a^2) using 1
  have e : (x^2+a^2)^(k-1) = (x^2+a^2)^k/(x^2+a^2) := by
    rw [eq_div_iff p.ne',← pow_succ,Nat.sub_add_cancel hk]
  rw [e,pow_succ]; norm_num; field_simp <;> ring

-- 336:82-337:5 claim QuadraticBase | (5.178) Initial arctangent primitive.
theorem p336_l82 (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => arctan (t/a)/a) (1/(x^2+a^2)) x := by
  convert! ((example_5_2_11 (x/a)).comp x ((hasDerivAt_id' x).div_const a)).div_const a using 1
  field_simp <;> ring

-- 337:6-11 open proposition proposition_5_7_2 | Assemble the rational, logarithmic and arctangent parts for arbitrary Q and track the common denominator before cancellation, lowering every positive multiplicity by one.
-- 337:12-52 claim ThreeSimplePoles | (5.179) Residue calculation and uniqueness of the linear system.
theorem p337_l12 (A B C : ℝ) :
    (A+B+C = 2 ∧ 3*A+B = 5 ∧ 2*A-2*B-C = 5) ↔ A = 2 ∧ B = -1 ∧ C = 1 := by
  constructor
  · rintro ⟨h,k,e⟩; constructor; linarith
    constructor <;> linarith
  rintro ⟨rfl,rfl,rfl⟩; norm_num

-- 337:53-66 open example example_5_7_13 | Final combined logarithm repeats x−1 in the denominator instead of x+1 and loses a pole.
-- 337:53-66 counterexample ThreePolesMistake | At x=2 the reciprocal-logarithm rates differ.
theorem example_5_7_13_obstruction :
    (2:ℝ)/(2-1)-1/(2-1)+1/(2+2) ≠ (2*2^2+5*2+5)/((2^2-1)*(2+2)) := by norm_num

-- 337:53-66 correction ThreePolesPrimitive | Retain the three logarithms on any pole-free interval.
theorem example_5_7_13_corrected (l : x-1 ≠ 0) (r : x+1 ≠ 0) (s : x+2 ≠ 0) :
    HasDerivAt (fun t => 2*log |t-1|-log |t+1|+log |t+2|)
      ((2*x^2+5*x+5)/((x^2-1)*(x+2))) x := by
  have d := hasDerivAt_id' x
  convert! (((example_5_2_6 (d.sub_const 1) l).const_mul 2).sub
    (example_5_2_6 (d.add_const 1) r)).add (example_5_2_6 (d.add_const 2) s) using 1
  rw [show x^2-1 = (x-1)*(x+1) by ring]; field_simp <;> ring

def improper14 (x : ℝ) :=
  (x^7-2*x^6+4*x^5-5*x^4+4*x^3-5*x^2-x)/((x-1)^2*(x^2+1)^2)

-- 338:4-60 claim RepeatedFactors | (5.180–182) Quotient x and partial fractions with A=−1,B=1,C=D=F=1,E=0.
theorem p338_l04 (h : x-1 ≠ 0) :
    improper14 x = x-1/(x-1)^2+1/(x-1)+(x+1)/(x^2+1)^2+1/(x^2+1) := by
  unfold improper14; field_simp <;> ring

-- 339:4-46 open example example_5_7_14 | The rational term in I₂ must have denominator 2(x²+1), not 2(x²+1)²; the final sum also omits −1/(2(x²+1)).
-- 339:4-46 counterexample RepeatedFactorsMistake | At x=2 compare the rate of the printed primitive with the integrand.
theorem example_5_7_14_obstruction :
    improper14 2 ≠ 2-1+((2^2+1)-4*2^2)/(2*(2^2+1)^3)+1+3/(2*(1+2^2)) := by
  norm_num [improper14]

-- 339:4-46 correction RepeatedFactorsPrimitive | Combine the two rational quadratic terms into (x−1)/(2(x²+1)).
theorem example_5_7_14_corrected (h : x-1 ≠ 0) :
    HasDerivAt (fun t => t^2/2+1/(t-1)+(t-1)/(2*(t^2+1))+log |t-1|+3/2*arctan t)
      (improper14 x) x := by
  have d := (hasDerivAt_id' x).sub_const 1
  have q := hasDerivAt_pow 2 x
  convert! ((((q.div_const 2).add ((hasDerivAt_const x (1:ℝ)).div d h)).add
    (d.div ((q.add_const 1).const_mul 2) (by positivity))).add
    (example_5_2_6 d h)).add ((example_5_2_11 x).const_mul (3/2)) using 1
  rw [p338_l04 h,add_comm 1 (x^2)]; norm_num; field_simp <;> ring

-- 339:49-58 definition RationalPair | Rational expressions are quotients of finite linear combinations of bivariate monomials where the denominator is nonzero.
def p339_l49 (R : ℝ → ℝ → ℝ) :=
  ∃ n : ℕ, ∃ P Q : Fin n → Fin n → ℝ, ∀ x y : ℝ,
    (∃ a b : ℝ, (∑ i, ∑ j, Q i j*a^i.val*b^j.val) ≠ 0) ∧
    ((∑ i, ∑ j, Q i j*x^i.val*y^j.val) ≠ 0 →
    R x y = (∑ i, ∑ j, P i j*x^i.val*y^j.val)/(∑ i, ∑ j, Q i j*x^i.val*y^j.val))

-- 339:59-340:25 claim UniversalSubstitution | Half-angle chart and its Jacobian away from odd multiples of π.
theorem p339_l59 (h : cos (x/2) ≠ 0) :
    let t := tan (x/2)
    cos x = (1-t^2)/(1+t^2) ∧ sin x = 2*t/(1+t^2) ∧
    HasDerivAt (fun y => tan (y/2)) ((1+t^2)/2) x := by
  have e : 1+tan (x/2)^2 = 1/cos (x/2)^2 := by
    rw [tan_eq_sin_div_cos]; field_simp; nlinarith [sin_sq_add_cos_sq (x/2)]
  dsimp; rw [e]
  refine ⟨?_,?_,by simpa [Function.comp_def,div_eq_mul_inv] using
    (example_5_2_2 h).comp x ((hasDerivAt_id' x).div_const 2)⟩
  · have a := cos_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
    rw [a,tan_eq_sin_div_cos]; field_simp; nlinarith [sin_sq_add_cos_sq (x/2)]
  have a := sin_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  rw [a,tan_eq_sin_div_cos]; field_simp <;> ring

-- 340:26-65 claim TangentSubstitution | Squared sine and cosine and the differential under t=tan x.
theorem p340_l26 (h : cos x ≠ 0) : cos x^2 = 1/(1+tan x^2) ∧
    sin x^2 = tan x^2/(1+tan x^2) ∧ HasDerivAt tan (1+tan x^2) x := by
  have e : 1+tan x^2 = 1/cos x^2 := by
    rw [tan_eq_sin_div_cos]; field_simp; nlinarith [sin_sq_add_cos_sq x]
  rw [e]; refine ⟨by simp,?_,example_5_2_2 h⟩
  rw [tan_eq_sin_div_cos]; field_simp

-- 340:66-96 claim OddFactorSubstitutions | Trade an odd factor for the differential of the complementary function.
theorem p340_l66 (R : ℝ → ℝ → ℝ) (x : ℝ) :
    -R (cos x) (1-cos x^2)*(-sin x) = R (cos x) (sin x^2)*sin x ∧
    R (1-sin x^2) (sin x)*cos x = R (cos x^2) (sin x)*cos x := by
  rw [show 1-cos x^2 = sin x^2 by linarith [sin_sq_add_cos_sq x],
      show 1-sin x^2 = cos x^2 by linarith [sin_sq_add_cos_sq x],neg_mul_neg]
  exact ⟨rfl,rfl⟩

-- 340:97-341:48 example ShiftedSinePrimitive | On each half-angle chart, patching across its poles requires separate constants.
theorem example_5_7_15 (h : cos (x/2) ≠ 0) :
    HasDerivAt (fun y => arctan ((3*tan (y/2)+1)/(2*√2))/√2) (1/(3+sin x)) x := by
  obtain ⟨_,k,d⟩ := p339_l59 h
  have z := ((d.const_mul 3).add_const 1).div_const (2*√2)
  convert! ((example_5_2_11 _).comp x z).div_const (√2) using 1
  have p : 0 < 3+sin x := by linarith [neg_one_le_sin x]
  rw [k] at p ⊢
  have hn : 3*(1+tan (x/2)^2)+2*tan (x/2) ≠ 0 := by nlinarith [sq_nonneg (tan (x/2)+1)]
  field_simp [show 0 < 1+tan (x/2)^2 by positivity] <;> ring_nf <;> norm_num [sq_sqrt]

-- 341:49-67 example SquaredSumPrimitive | Tangent chart omits cos x=0; the equivalent quotient −cos x/(sin x+cos x) extends there.
theorem example_5_7_16 (h : sin x+cos x ≠ 0) :
    HasDerivAt (fun t => -cos t/(sin t+cos t)) (1/(sin x+cos x)^2) x := by
  convert! (p330_l19 x).div ((hasDerivAt_sin x).add (hasDerivAt_cos x)) h using 1
  simp only [Pi.add_apply]; field_simp; nlinarith [sin_sq_add_cos_sq x]

-- 341:68-145 example TripleAnglePrimitive | Equivalent chart-free ratio with √6/3 for √(2/3); avoid both logarithmic zeros.
theorem example_5_7_17 (h : 2*sin (3*x)^2-3*cos (3*x)^2+1 ≠ 0) :
    let A := fun t => 3*sin (3*t)-√6*cos (3*t)
    let B := fun t => 3*sin (3*t)+√6*cos (3*t)
    HasDerivAt (fun t => (log |A t|-log |B t|)/(6*√6)) (1/(2*sin (3*x)^2-3*cos (3*x)^2+1)) x := by
  intro A B
  have e : A x*B x = 3*(2*sin (3*x)^2-3*cos (3*x)^2+1) := by
    unfold A B; ring_nf; norm_num [sq_sqrt]; linarith [sin_sq_add_cos_sq (x*3)]
  have m : A x*B x ≠ 0 := by rw [e]; exact mul_ne_zero (by norm_num) h
  have d := (hasDerivAt_id' x).const_mul 3
  have s := d.sin.const_mul 3
  have c := d.cos.const_mul (√6)
  convert! ((example_5_2_6 (s.sub c) (left_ne_zero_of_mul m)).sub
    (example_5_2_6 (s.add c) (right_ne_zero_of_mul m))).div_const (6*√6) using 1
  rw [show 2*sin (3*x)^2-3*cos (3*x)^2+1 = A x*B x/3 by linarith]
  have l := left_ne_zero_of_mul m
  have r := right_ne_zero_of_mul m
  unfold A B at *
  simp only [Pi.add_apply,Pi.sub_apply]
  field_simp <;> ring_nf; linear_combination (-6*√6) * (sin_sq_add_cos_sq (x*3))

-- 342:4-24 example SinePowerPrimitive | Substitute sine and integrate two negative integer powers.
theorem example_5_7_18 (h : sin x ≠ 0) :
    HasDerivAt (fun t => 1/(4*sin t^4)-1/(6*sin t^6)) (cos x^3/sin x^7) x := by
  have d := hasDerivAt_sin x
  have a := hasDerivAt_const x (1:ℝ)
  convert! (a.div ((d.pow 4).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ h))).sub
    (a.div ((d.pow 6).const_mul 6) (mul_ne_zero (by norm_num) (pow_ne_zero _ h))) using 1
  norm_num; field_simp <;> ring_nf
  rw [show cos x^3 = cos x*(1-sin x^2) by nlinarith [congrArg (fun y => y*cos x) (sin_sq_add_cos_sq x)]]
  ring

abbrev LostOscillatoryFactor := @p334_l19_obstruction
abbrev LinearPowerPrimitive := @p336_l04
abbrev TranslateQuadratic := @p336_l15
abbrev QuadraticNumeratorPrimitive := @p336_l36
abbrev QuadraticReduction := @p336_l51
abbrev QuadraticBase := @p336_l82
abbrev ThreeSimplePoles := @p337_l12
abbrev ThreePolesMistake := @example_5_7_13_obstruction
abbrev ThreePolesPrimitive := @example_5_7_13_corrected
abbrev RepeatedFactors := @p338_l04
abbrev RepeatedFactorsMistake := @example_5_7_14_obstruction
abbrev RepeatedFactorsPrimitive := @example_5_7_14_corrected
abbrev RationalPair := @p339_l49
abbrev UniversalSubstitution := @p339_l59
abbrev TangentSubstitution := @p340_l26
abbrev OddFactorSubstitutions := @p340_l66
abbrev ShiftedSinePrimitive := @example_5_7_15
abbrev SquaredSumPrimitive := @example_5_7_16
abbrev TripleAnglePrimitive := @example_5_7_17
abbrev SinePowerPrimitive := @example_5_7_18

end
end Zorich.MathematicalAnalysis1.Chapter05
