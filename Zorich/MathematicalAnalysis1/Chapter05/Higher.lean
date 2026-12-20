import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Zorich.MathematicalAnalysis1.Chapter05.Frames
import Zorich.MathematicalAnalysis1.Chapter03.Expansions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.DSlope

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Filter Topology Set

-- 227:48-228:21 definition HigherRate | The zeroth derivative is the function; higher derivatives iterate domain-relative differentiation.
theorem definition_5_2 (n : ℕ) (E : Set ℝ) (f : ℝ → ℝ) :
    iteratedDerivWithin 0 f E = f ∧
    iteratedDerivWithin (n+1) f E = derivWithin (iteratedDerivWithin n f E) E :=
  ⟨by simp,iteratedDerivWithin_succ⟩

-- 228:22-28 definition ContinuousRates | Cⁿ on an accumulating domain with zeroth continuity included.
abbrev p228_l22 (n : ℕ) (E : Set ℝ) (f : ℝ → ℝ) := ContDiffOn ℝ n f E

-- 228:35-40 example RepeatedFixedBase | Positive base exponential at every order.
theorem example_5_2_16 (n : ℕ) {a : ℝ} (h : 0 < a) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => a^y) x = a^x*log a^n := by
  simp_rw [rpow_def_of_pos h,iteratedDeriv_exp_const_mul,mul_comm]

-- 228:41-46 example RepeatedExponential | Every derivative is the exponential.
theorem example_5_2_17 (n : ℕ) : iteratedDeriv n exp = exp := by
  simpa using iteratedDeriv_exp_const_mul n 1

-- 228:47-52 example RepeatedSine | Phase advances by π/2 at each step.
theorem example_5_2_18 (n : ℕ) : iteratedDeriv n sin = fun x => sin (x+n*π/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]; ext x
    rw [(((hasDerivAt_id' x).add_const (n*π/2)).sin).deriv]
    push_cast; rw [show x+((n:ℝ)+1)*π/2 = x+n*π/2+π/2 by ring,sin_add_pi_div_two,mul_one]

-- 228:53-58 example RepeatedCosine | Apply the sine formula one step later.
theorem example_5_2_19 (n : ℕ) : iteratedDeriv n cos = fun x => cos (x+n*π/2) := by
  have h := example_5_2_18 (n+1)
  rw [iteratedDeriv_succ',Real.deriv_sin] at h
  rw [h]; ext x; push_cast
  rw [show x+((n:ℝ)+1)*π/2 = x+n*π/2+π/2 by ring,sin_add_pi_div_two]

open Chapter03 (falling)

-- 228:59-64 example ShiftedRealPowers | Repeated rates on the positive-base domain, allowing any fixed translation.
theorem example_5_2_20 (n : ℕ) (a b x : ℝ) (h : 0 < b+x) :
    iteratedDeriv n (fun y => (b+y)^a) x = falling a n * (b+x)^(a-n) := by
  induction n generalizing x with
  | zero => simp [falling]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have e : iteratedDeriv n (fun y => (b+y)^a) =ᶠ[𝓝 x]
        fun y => falling a n * (b+y)^(a-n) := by
      filter_upwards [lt_mem_nhds (show -b < x by linarith)] with y hy
      exact ih y (by change -b < y at hy; linarith)
    rw [e.deriv_eq,(((hasDerivAt_id' x).const_add b).rpow_const (.inl h.ne') (p := a-n)
      |>.const_mul (falling a n)).deriv]
    simp [falling,Finset.prod_range_succ,sub_add_eq_sub_sub,mul_assoc]

-- 228:65-70 example RepeatedRealPowers | Set the translation equal to zero.
theorem example_5_2_21 (n : ℕ) (a x : ℝ) (h : 0 < x) :
    iteratedDeriv n (fun y => y^a) x = falling a n * x^(a-n) := by
  simpa using example_5_2_20 n a 0 x (by simpa)

-- 228:81-86 example RepeatedLog | Index n+1 starts with the first derivative. Integer powers retain the negative ray.
theorem example_5_2_23 (n : ℕ) (x : ℝ) (h : x ≠ 0) :
    iteratedDeriv (n+1) (fun y => log |y|) x = (-1:ℝ)^n*n.factorial*x^(-(n:ℤ)-1) := by
  induction n generalizing x with
  | zero => simpa [one_div] using (example_5_1_11 x h).deriv
  | succ n ih =>
    have e : iteratedDeriv (n+1) (fun y => log |y|) =ᶠ[𝓝 x]
        fun y => (-1:ℝ)^n*n.factorial*y^(-(n:ℤ)-1) := by
      filter_upwards [eventually_ne_nhds h] with y hy using ih y hy
    rw [iteratedDeriv_succ,e.deriv_eq,((hasDerivAt_zpow (-(n:ℤ)-1) x (.inl h)).const_mul
      ((-1:ℝ)^n*n.factorial)).deriv,Nat.factorial_succ,pow_succ]
    push_cast; rw [show -((n:ℤ)+1)-1 = -(n:ℤ)-1-1 by ring]; ring

-- 228:71-80 example RepeatedLogBase | Carry the constant reciprocal of the log of the base through all derivatives.
theorem example_5_2_22 (n : ℕ) (a x : ℝ) (ha : 0 < a) (hn : a ≠ 1) (h : x ≠ 0) :
    iteratedDeriv (n+1) (fun y => logb a |y|) x =
      (-1:ℝ)^n*n.factorial*x^(-(n:ℤ)-1)/log a := by
  simp only [logb,div_eq_mul_inv,iteratedDeriv_mul_const_field,example_5_2_23 n x h]

-- 228:87-229:72 example LeibnizContinuousCase | (5.44) Relative Leibniz expansion for Cⁿ factors.
theorem example_5_2_24_continuous {E : Set ℝ} (h : UniqueDiffOn ℝ E) {x : ℝ} (hx : x ∈ E)
    (n : ℕ) {f g : ℝ → ℝ} (a : ContDiffWithinAt ℝ n f E x) (b : ContDiffWithinAt ℝ n g E x) :
    iteratedDerivWithin n (f*g) E x = ∑ i ∈ Finset.range (n+1),
      n.choose i * iteratedDerivWithin i f E x * iteratedDerivWithin (n-i) g E x :=
  iteratedDerivWithin_mul hx h a b

-- 228:87–229:72 Combine the two differentiated sums by Pascal's rule.
private lemma collectLeibniz (n : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (F i + F (i+1)) =
    ∑ i ∈ Finset.range (n+2), ((n+1).choose i : ℝ) * F i := by
  simp only [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n := n),Finset.sum_range_succ' (n := n+1)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,Finset.sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  simp only [Finset.sum_range_succ (n := n),Nat.choose_self,Nat.cast_one,one_mul,
    Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero]
  abel

-- The highest-order rates need only exist on the common set.
theorem example_5_2_24 {E : Set ℝ} (h : UniqueDiffOn ℝ E) (n : ℕ) {u v : ℝ → ℝ}
    (du : ∀ i < n, DifferentiableOn ℝ (iteratedDerivWithin i u E) E)
    (dv : ∀ i < n, DifferentiableOn ℝ (iteratedDerivWithin i v E) E)
    (x : ℝ) (hx : x ∈ E) :
    iteratedDerivWithin n (u*v) E x = ∑ i ∈ Finset.range (n+1),
      n.choose i * (iteratedDerivWithin (n-i) u E x * iteratedDerivWithin i v E x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let U i := iteratedDerivWithin i u E
    let V i := iteratedDerivWithin i v E
    let F (i : ℕ) := U (n+1-i) x * V i x
    have rate (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
        HasDerivWithinAt (fun y => (n.choose i : ℝ) * (U (n-i) y * V i y))
          ((n.choose i : ℝ) * (F i + F (i+1))) E x := by
      have le := Finset.mem_range.mp hi
      have a : HasDerivWithinAt (U (n-i)) (U (n-i+1) x) E x := by
        unfold U
        rw [iteratedDerivWithin_succ]
        exact (du _ (by omega) x hx).hasDerivWithinAt
      have b : HasDerivWithinAt (V i) (V (i+1) x) E x := by
        unfold V
        rw [iteratedDerivWithin_succ]
        exact (dv _ le x hx).hasDerivWithinAt
      simpa only [F,show n+1-i = n-i+1 by omega,Nat.succ_sub_succ_eq_sub,Pi.mul_apply] using
        (a.mul b).const_mul (n.choose i : ℝ)
    rw [iteratedDerivWithin_succ]
    change _ = ∑ i ∈ Finset.range (n+2), ((n+1).choose i : ℝ) * F i
    rw [← collectLeibniz]
    have prev := ih (fun i hi => du i (by omega)) (fun i hi => dv i (by omega))
    exact ((HasDerivWithinAt.fun_sum (A := fun i y =>
      (n.choose i : ℝ) * (U (n-i) y * V i y)) rate).congr prev (prev x hx)).derivWithin (h x hx)

abbrev LeibnizProduct := @example_5_2_24

-- 229:73-99 example MonomialJet | A monomial contributes exactly its factorial at zero at the matching order and zero otherwise.
theorem example_5_2_25_monomial (m k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun x : ℝ => x^m) x = m.descFactorial k*x^(m-k) ∧
    iteratedDeriv k (fun x : ℝ => x^m) 0 = if k = m then m.factorial else 0 :=
  ⟨iteratedDeriv_pow _ _,iteratedDeriv_fun_pow_zero⟩

-- 229:73-99 example PolynomialJet | Full coefficient extraction, including the orders beyond the last coefficient.
theorem example_5_2_25 (n k : ℕ) (c : ℕ → ℝ) :
    iteratedDeriv k (fun x => ∑ i ∈ Finset.range (n+1), c i*x^i) 0 =
      if k ≤ n then k.factorial*c k else 0 := by
  classical
  have aux (s : Finset ℕ) : iteratedDeriv k (fun x => ∑ i ∈ s, c i*x^i) 0 =
      ∑ i ∈ s, c i * (if k=i then (i.factorial:ℝ) else 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      change iteratedDeriv k ((fun x : ℝ => c i*x^i) +
        (fun x => ∑ j ∈ s, c j*x^j)) 0 = _
      rw [iteratedDeriv_add (by fun_prop) (by fun_prop),iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_pow_zero,ih]
      split_ifs <;> simp
  rw [aux]
  simp [mul_ite,Finset.sum_ite_eq,Nat.lt_succ_iff,mul_comm]

-- 229:100-230:30 example QuadraticSineJet | Differentiate the reduced three-term Leibniz expression inductively.
theorem example_5_2_26 (n : ℕ) :
    iteratedDeriv n (fun x => x^2*sin x) =
      fun x => (x^2-n*((n:ℝ)-1))*sin (x+n*π/2) - 2*n*x*cos (x+n*π/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]; ext x
    have a := hasDerivAt_id' x
    have b := a.add_const (n*π/2)
    have rate := ((((a.pow 2).sub_const (n*((n:ℝ)-1))).mul b.sin).sub
      ((a.const_mul (2*(n:ℝ))).mul b.cos)).deriv
    simp only [Pi.pow_apply, Pi.mul_def, Pi.sub_def] at rate
    rw [rate]
    push_cast
    rw [show x+((n:ℝ)+1)*π/2 = x+n*π/2+π/2 by ring,sin_add_pi_div_two,cos_add_pi_div_two]
    ring

-- 230:31–46 Apply (5.44) to f′(x)(1+x²) = 1. Only three terms survive.
theorem arctanRecurrence (n : ℕ) (x : ℝ) :
    (1+x^2)*iteratedDeriv (n+2) arctan x +
    2*(n+1:ℝ)*x*iteratedDeriv (n+1) arctan x +
    (n+1:ℝ)*n*iteratedDeriv n arctan x = 0 := by
  let q (x : ℝ) := 1+x^2
  have ident : deriv arctan * q = fun _ => 1 := by
    ext t
    rw [Pi.mul_apply,Real.deriv_arctan]
    exact one_div_mul_cancel (by positivity)
  have D (i : ℕ) : Differentiable ℝ (iteratedDeriv i (deriv arctan)) := by
    rw [← iteratedDeriv_succ']
    exact (contDiff_arctan (n := i+2)).differentiable_iteratedDeriv _ (by push_cast; norm_cast; omega)
  have Q (i : ℕ) : Differentiable ℝ (iteratedDeriv i q) := by
    have c : ContDiff ℝ (i+1) q := by unfold q; fun_prop
    exact c.differentiable_iteratedDeriv _ (by norm_cast; omega)
  have P := example_5_2_24 (u := deriv arctan) (v := q) uniqueDiffOn_univ (n+1)
    (fun i _ => by rw [iteratedDerivWithin_univ]; exact (D i).differentiableOn)
    (fun i _ => by rw [iteratedDerivWithin_univ]; exact (Q i).differentiableOn)
    x (mem_univ _)
  simp only [iteratedDerivWithin_univ,ident,iteratedDeriv_const,Nat.succ_ne_zero,if_false,
    ← iteratedDeriv_succ'] at P
  have q1 : iteratedDeriv 1 q x = 2*x := by
    unfold q
    rw [iteratedDeriv_const_add (by decide),iteratedDeriv_pow]
    norm_num
  have q2 : iteratedDeriv 2 q x = 2 := by
    unfold q
    rw [iteratedDeriv_const_add (by decide),iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have q3 (i : ℕ) : iteratedDeriv (i+1+1+1) q x = 0 := by
    unfold q
    rw [iteratedDeriv_const_add (by omega),iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
  cases n with
  | zero =>
    norm_num [Finset.sum_range_succ,q1] at P
    unfold q at P
    norm_num [Real.deriv_arctan]
    linear_combination -P
  | succ m =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ'] at P
    have C : ((m+2).choose 2:ℝ)*2 = (m+2:ℝ)*(m+1:ℝ) := by
      have c := Nat.choose_succ_right_eq (m+2) 1
      rw [Nat.choose_one_right, show m+2-1 = m+1 by omega] at c
      exact_mod_cast c
    simp only [q3,q2,q1,mul_zero,Finset.sum_const_zero,zero_add,iteratedDeriv_zero,
      Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one,one_mul,Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub] at P
    unfold q at P
    push_cast at P ⊢
    linear_combination -P - iteratedDeriv (m+1) arctan x * C

theorem example_5_2_27 (m : ℕ) :
    iteratedDeriv (2*m) arctan 0 = 0 ∧
    iteratedDeriv (2*m+1) arctan 0 = (-1:ℝ)^m * (2*m).factorial := by
  have step (k : ℕ) : iteratedDeriv (k+2) arctan 0 =
      -((k:ℝ)+1)*k*iteratedDeriv k arctan 0 := by
    have h := arctanRecurrence k 0
    norm_num at h
    linear_combination h
  induction m with
  | zero => simp [Real.deriv_arctan]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega,step,ih.1,mul_zero,
      show 2*m+2+1 = 2*m+1+2 by omega,step,ih.2,Nat.factorial_succ,Nat.factorial_succ]
    refine ⟨rfl,?_⟩
    push_cast
    rw [pow_succ]
    ring

abbrev ArctangentRates := @example_5_2_27

-- 230:47-64 example ZeroAcceleration | On the real line zero acceleration is equivalent to constant velocity and hence affine position.
theorem example_5_2_28 {f : ℝ → ℝ} (h : Differentiable ℝ f) (k : Differentiable ℝ (deriv f)) :
    (∀ x, deriv (deriv f) x = 0) ↔ ∃ a b : ℝ, f = fun x => a*x+b := by
  constructor
  · intro z
    have e (x) := is_const_of_deriv_eq_zero k z x 0
    have p (x) : HasDerivAt (fun x => f x-deriv f 0*x) 0 x := by
      simpa [e x,Pi.sub_def] using (h x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul (deriv f 0))
    refine ⟨deriv f 0,f 0,?_⟩; ext x
    have w := is_const_of_deriv_eq_zero (fun x => (p x).differentiableAt) (fun x => (p x).deriv) x 0
    linarith
  rintro ⟨a,b,rfl⟩ x
  simp

-- 230:65-231:43 example SecondParametricRate | Differentiate the first parametric slope with respect to x via the inverse.
theorem example_5_2_29 {x y t : ℝ → ℝ} {s u v a b : ℝ}
    (hx : HasDerivAt x u s) (h : u ≠ 0) (hy : HasDerivAt y v s)
    (ha : HasDerivAt (deriv x) a s) (hb : HasDerivAt (deriv y) b s)
    (k : t (x s) = s) (j : ContinuousAt t (x s)) (e : ∀ᶠ z in 𝓝 (x s), x (t z) = z) :
    HasDerivAt ((deriv y / deriv x) ∘ t) ((u*b-a*v)/u^3) (x s) := by
  convert p223_l25 hx (hb.div ha (by rwa [hx.deriv])) h k j e using 1
  rw [hx.deriv,hy.deriv]; ring

-- 231:44-69 claim DoubleExponential | Explicit substitution t=eˣ gives the same first and second rates; (5.2.5) iterates on each resulting rate.
theorem p231_l44 (x : ℝ) :
    HasDerivAt (fun z => exp (exp z)) (exp x*exp (exp x)) x ∧
    HasDerivAt (fun z => exp z*exp (exp z)) (exp x*(exp x+1)*exp (exp x)) x := by
  have h := hasDerivAt_exp x
  exact ⟨by simpa [mul_comm] using h.exp,by convert! h.mul h.exp using 1 <;> ring⟩

abbrev HigherRate := @definition_5_2
abbrev ContinuousRates := @p228_l22
abbrev RepeatedFixedBase := @example_5_2_16
abbrev RepeatedExponential := @example_5_2_17
abbrev RepeatedSine := @example_5_2_18
abbrev RepeatedCosine := @example_5_2_19
abbrev ShiftedRealPowers := @example_5_2_20
abbrev RepeatedRealPowers := @example_5_2_21
abbrev RepeatedLog := @example_5_2_23
abbrev RepeatedLogBase := @example_5_2_22
abbrev LeibnizContinuousCase := @example_5_2_24_continuous
abbrev MonomialJet := @example_5_2_25_monomial
abbrev PolynomialJet := @example_5_2_25
abbrev QuadraticSineJet := @example_5_2_26
abbrev ZeroAcceleration := @example_5_2_28
abbrev SecondParametricRate := @example_5_2_29
abbrev DoubleExponential := @p231_l44

end
end Zorich.MathematicalAnalysis1.Chapter05
