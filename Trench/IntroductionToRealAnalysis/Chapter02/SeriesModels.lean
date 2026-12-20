import Trench.IntroductionToRealAnalysis.Chapter02.EndpointTaylor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §2.5. Comparing normalized errors for sine, exponential and a flat germ. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Real Filter Topology Set

theorem expTower (k : ℕ) : iteratedDeriv k exp = exp := by
  rw [iteratedDeriv_eq_iterate,iter_deriv_exp]

theorem expPoint (n : ℕ) (a : ℝ) : p082_l40 n exp a :=
  pointOfTower fun k _ => by rw [expTower]; exact differentiable_exp

def expPrefix (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (n+1), x^j/(j.factorial:ℝ)

theorem expPolynomial (n : ℕ) : p108_l19 exp n 0 = expPrefix n := by
  rw [(p108_l27 ..).1]
  funext x
  simp [p107_l35,jet,expTower,expPrefix,div_eq_mul_inv,mul_comm]

-- @110:17-39 ExponentialTaylorAtZero
theorem example_2_5_1 (n : ℕ) :
    iteratedDeriv n exp = exp ∧ p108_l19 exp n 0 = expPrefix n ∧
    Tendsto (fun x => (exp x-expPrefix n x)/x^n) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨expTower n,expPolynomial n,?_⟩
  cases n with
  | zero =>
    simpa [expPrefix] using (continuousAt_iff_punctured_nhds.mp
      (continuous_exp.continuousAt (x := 0))).sub_const 1
  | succ n => simpa only [expPolynomial, sub_zero] using theorem_2_5_1 (expPoint (n+1) 0)

-- @106:30-38 ExponentialWithFactorialDenominators
theorem exercise_2_4_38_corrected (n : ℕ) :
    Tendsto (fun x => (exp x-expPrefix n x)/x^n) (𝓝[≠] 0) (𝓝 0) :=
  (example_2_5_1 n).2.2

-- @106:30-38 MultiplicationByFactorialsFails
theorem exercise_2_4_38_counterexample :
    Tendsto (fun x => (exp x - ∑ j ∈ Finset.range 3, x^j*(j.factorial:ℝ))/x^2)
      (𝓝[≠] 0) (𝓝 (-3/2)) := by
  have t := (exercise_2_4_38_corrected 2).sub_const (3/2)
  rw [zero_sub,← neg_div] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  norm_num [expPrefix,Finset.sum_range_succ,Nat.factorial]
  field_simp; ring

def factorialRemainder (n : ℕ) (x : ℝ) :=
  exp x - ∑ j ∈ Finset.range (n+1), x^j*(j.factorial:ℝ)

theorem factorialStep (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    factorialRemainder (n+3) x/x^2 =
      factorialRemainder (n+2) x/x^2 - x^(n+1)*((n+3).factorial:ℝ) := by
  unfold factorialRemainder
  rw [Finset.sum_range_succ _ (n+3),show x^(n+3) = x^(n+1)*x^2 by rw [← pow_add]]
  field_simp
  ring

theorem firstMismatch (n : ℕ) :
    Tendsto (fun x => factorialRemainder (n+2) x/x^2) (𝓝[≠] 0) (𝓝 (-3/2)) := by
  induction n with
  | zero => exact exercise_2_4_38_counterexample
  | succ n ih =>
    have t := ih.sub (((approach 0).pow (n+1)).mul_const ((n+3).factorial:ℝ))
    rw [zero_pow (by omega : n+1 ≠ 0),zero_mul,sub_zero] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    exact (factorialStep n x hx).symm

-- @106:30-38 LimitsForFactorialsInTheNumerator
theorem exercise_2_4_38 :
    Tendsto (fun x => factorialRemainder 1 x/x) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x => factorialRemainder 2 x/x^2) (𝓝[≠] 0) (𝓝 (-3/2)) ∧
    (∀ k : ℕ, 0 < k → Tendsto (fun x => factorialRemainder (2*k+2) x/x^(2*k+2))
      (𝓝[≠] 0) atBot) ∧
    (∀ k : ℕ, let u := fun x => factorialRemainder (2*k+3) x/x^(2*k+3)
              Tendsto u (𝓝[<] 0) atTop ∧ Tendsto u (𝓝[>] 0) atBot) := by
  have factor (n : ℕ) (x : ℝ) :
      1/x^n * (factorialRemainder (n+2) x/x^2) = factorialRemainder (n+2) x/x^(n+2) := by
    rw [pow_add,div_mul_div_comm,one_mul]
  have neg : (-3/2:ℝ) < 0 := by norm_num
  refine ⟨?_,firstMismatch 0,fun k hk => ?_,fun k => ?_⟩
  · simpa [factorialRemainder,expPrefix,Finset.sum_range_succ] using exercise_2_4_38_corrected 1
  · have t := (exercise_2_1_22_c 0 hk).atTop_mul_neg neg (firstMismatch (2*k))
    simpa only [sub_zero,factor] using t
  · obtain ⟨l,r⟩ := theorem_2_1_6.mp (firstMismatch (2*k+1))
    have m : Tendsto (fun x : ℝ => 1/x^(2*k+1)) (𝓝[>] 0) atTop := by
      simpa [Function.comp_def,one_div] using (exercise_2_1_24_c k).comp (shiftRight 0)
    exact ⟨by simpa only [sub_zero,factor] using (exercise_2_1_20_f 0 k).atBot_mul_neg neg l,
      by simpa only [factor] using m.atTop_mul_neg neg r⟩

-- @105:62-69 ExponentialReciprocalCancellation
theorem exercise_2_4_14 :
    Tendsto (fun x => 1/(exp x-1)-1/x) (𝓝[≠] 0) (𝓝 (-1/2)) := by
  have u := firstCoefficient (expPoint 2 0)
  have v := atOrigin ((hasDerivAt_exp 0).sub_const 1) (by simp)
  norm_num [jet,expTower,expPolynomial,expPrefix,Finset.sum_range_succ,Nat.factorial] at u v
  have w := u.neg.div v one_ne_zero
  norm_num at w
  rw [neg_div]
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  have n : exp x-1 ≠ 0 := sub_ne_zero.mpr (by simpa using h)
  simp only [Pi.div_apply,Pi.neg_apply]
  field_simp; ring

theorem sinePoint (n : ℕ) (a : ℝ) : p082_l40 n sin a :=
  pointOfTower fun k _ => differentiable_iteratedDeriv_sin k

theorem sinePolynomial (n : ℕ) (x : ℝ) :
    p108_l19 sin (2*n+1) 0 x = ∑ j ∈ Finset.range (n+1),
      (-1:ℝ)^j * x^(2*j+1) / ((2*j+1).factorial:ℝ) := by
  induction n with
  | zero => simp [expansionStep,jet,p108_l19]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,expansionStep,expansionStep,ih,
      Finset.sum_range_succ _ (n+1)]
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    simp only [jet,iteratedDeriv_odd_sin,iteratedDeriv_even_sin]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

-- @106:39-49 AlternatingSineRemainder
theorem exercise_2_4_39 (n : ℕ) :
    Tendsto (fun x => (sin x - ∑ j ∈ Finset.range (n+1),
      (-1:ℝ)^j * x^(2*j+1) / ((2*j+1).factorial:ℝ))/x^(2*n+1)) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [sinePolynomial,sub_zero] using theorem_2_5_1 (sinePoint (2*n+1) 0)

-- @106:6-10 SineFifthCoefficient
theorem exercise_2_4_32 : Tendsto (fun x => (sin x-x+x^3/6)/x^5) (𝓝[≠] 0) (𝓝 (1/120)) := by
  have t := (exercise_2_4_39 2).add_const (1/120)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp; ring

theorem expRemainder (n : ℕ) {x : ℝ} (h : 0 < x) :
    ∃ y ∈ Ioo 0 x, exp x - expPrefix n x = exp y / ((n+1).factorial:ℝ)*x^(n+1) := by
  simpa only [expPolynomial,expTower,uIoo_of_lt h,sub_zero] using
    theorem_2_5_4 h.ne (fun y _ => expPoint (n+1) y)

-- @112:45-50 QuadraticExponentialEstimateAtOneTenth
theorem p112_l45 : p108_l19 exp 2 0 0.1 = 1.105 := by
  rw [expPolynomial]
  norm_num [expPrefix,Finset.sum_range_succ,Nat.factorial]

-- @113:12-36 ExponentialAtOneTenth
theorem example_2_5_6 : (1.105:ℝ) < exp 0.1 ∧ exp 0.1 < 1.1052 := by
  obtain ⟨y,m,h⟩ := expRemainder 2 (show (0:ℝ) < 0.1 by norm_num)
  norm_num [expPrefix,Finset.sum_range_succ,Nat.factorial] at h
  constructor <;> linarith [exp_pos y,exp_lt_exp.mpr m.2]

-- @120:43-58 TwoSidedExponentialEstimate
theorem exercise_2_5_17 (n : ℕ) {x : ℝ} (h : 0 < x)
    (p : x < ((n+1).factorial:ℝ)^((1:ℝ)/((n:ℝ)+1))) :
    expPrefix n x < expPrefix (n+1) x ∧ expPrefix (n+1) x < exp x ∧
    exp x < (1-x^(n+1)/((n+1).factorial:ℝ))⁻¹ * expPrefix n x := by
  have q := pow_lt_pow_left₀ p h.le (by omega : n+1 ≠ 0)
  rw [← rpow_mul_natCast (by positivity : (0:ℝ) ≤ (n+1).factorial),
    show (1:ℝ)/((n:ℝ)+1)*↑(n+1) = 1 by push_cast; field_simp,rpow_one] at q
  obtain ⟨u,m,w⟩ := expRemainder n h
  obtain ⟨v,l,z⟩ := expRemainder (n+1) h
  refine ⟨?_,sub_pos.mp (z.symm ▸ (by positivity : 0 < exp v /
    ((n+1+1).factorial:ℝ)*x^(n+1+1))),?_⟩
  · unfold expPrefix; rw [Finset.sum_range_succ _ (n+1)]
    exact lt_add_of_pos_right _ (by positivity)
  · have p' : 0 < 1-x^(n+1)/((n+1).factorial:ℝ) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr q)
    rw [inv_mul_eq_div,lt_div_iff₀ p']
    have t := mul_lt_mul_of_pos_right (exp_lt_exp.mpr m.2)
      (show (0:ℝ) < x^(n+1)/((n+1).factorial:ℝ) by positivity)
    simp only [div_eq_mul_inv] at w t ⊢
    linarith

def flat (x : ℝ) := expNegInvGlue (x^2)

theorem flatModel (x : ℝ) : flat x = if x = 0 then 0 else exp (-1/x^2) := by
  by_cases h : x = 0
  · simp [flat,h]
  · simp [flat,expNegInvGlue,(sq_pos_of_ne_zero h).not_ge,h,neg_div,one_div]

theorem flatPower (n : ℕ) : Tendsto (fun x => flat x/x^n) (𝓝[≠] 0) (𝓝 0) := by
  have t := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X^n)).comp
    (show Tendsto (fun x : ℝ => x^2) (𝓝[≠] 0) (𝓝 0) by simpa using (approach 0).pow 2)
  have u := t.mul ((approach 0).pow n)
  rw [zero_mul] at u
  refine u.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  simp only [flat,Function.comp_def,Polynomial.eval_pow,Polynomial.eval_X,inv_pow,← pow_mul,
    mul_comm 2 n,pow_mul]
  field_simp
  rw [← pow_mul,← pow_mul,Nat.mul_comm n 2,mul_comm]

-- @106:50-56 FlatExponentialAllIntegralOrders
theorem exercise_2_4_40 (n : ℤ) :
    Tendsto (fun x : ℝ => exp (-1/x^2)/x^n) (𝓝[≠] 0) (𝓝 0) := by
  have e : (fun x : ℝ => exp (-1/x^2)/x^n) =ᶠ[𝓝[≠] 0] fun x => flat x / x^n := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp [flatModel,hx]
  rw [tendsto_congr' e]
  cases n with
  | ofNat k => simpa using flatPower k
  | negSucc k =>
    have u := (flatPower 0).mul ((approach 0).pow (k+1))
    simpa [zpow_negSucc] using u

theorem flatD (k : ℕ) : Differentiable ℝ (iteratedDeriv k flat) := by
  have d : ContDiff ℝ (k+1 : ℕ) flat :=
    expNegInvGlue.contDiff.comp (contDiff_id.pow 2)
  exact (contDiff_nat_iff_iteratedDeriv.mp d).2 k (Nat.lt_succ_self _)

-- @116:19-28 FlatExponentialWithZeroTaylorPolynomials
theorem exercise_2_5_1 (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n flat) ∧ ∀ x, p108_l19 flat n 0 x = 0 := by
  refine ⟨flatD n,?_⟩
  cases n with
  | zero => simp [p108_l19,flatModel]
  | succ n =>
    have u : ∀ j ≤ n+1, (0:ℝ) = jet flat 0 j :=
      exercise_2_5_8_b (u := fun _ => 0) (pointOfTower fun k _ => flatD k)
        (by simpa [p107_l35] using flatPower (n+1))
    intro x
    rw [(p108_l27 ..).1]
    exact Finset.sum_eq_zero fun j hj => by
      rw [← u j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),zero_mul]

-- @119:56-58 FlatMinimum
theorem exercise_2_5_14 :
    IsLocalMin flat 0 ∧ ∀ n, Differentiable ℝ (iteratedDeriv n flat) ∧
      iteratedDeriv n flat 0 = 0 := by
  refine ⟨Eventually.of_forall fun x => ?_,fun n => ⟨flatD n,?_⟩⟩
  · simpa [flat] using expNegInvGlue.nonneg (x^2)
  · have h := (p108_l27 flat n 0).2.1 n le_rfl
    rw [show p108_l19 flat n 0 = fun _ => 0 from funext (exercise_2_5_1 n).2] at h
    rw [← h]
    clear h
    induction n with
    | zero => simp
    | succ n ih => simpa [iteratedDeriv_succ'] using ih

abbrev ExponentialTaylorAtZero := @example_2_5_1
abbrev ExponentialWithFactorialDenominators := @exercise_2_4_38_corrected
abbrev MultiplicationByFactorialsFails := @exercise_2_4_38_counterexample
abbrev LimitsForFactorialsInTheNumerator := @exercise_2_4_38
abbrev ExponentialReciprocalCancellation := @exercise_2_4_14
abbrev AlternatingSineRemainder := @exercise_2_4_39
abbrev SineFifthCoefficient := @exercise_2_4_32
abbrev QuadraticExponentialEstimateAtOneTenth := @p112_l45
abbrev ExponentialAtOneTenth := @example_2_5_6
abbrev TwoSidedExponentialEstimate := @exercise_2_5_17
abbrev FlatExponentialAllIntegralOrders := @exercise_2_4_40
abbrev FlatExponentialWithZeroTaylorPolynomials := @exercise_2_5_1
abbrev FlatMinimum := @exercise_2_5_14

end
end Trench.IntroductionToRealAnalysis.Chapter02
