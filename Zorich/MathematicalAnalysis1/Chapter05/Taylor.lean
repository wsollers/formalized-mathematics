import Zorich.MathematicalAnalysis1.Chapter05.Mean
import Zorich.MathematicalAnalysis1.Chapter03.Tests
import Mathlib.Analysis.Calculus.Taylor

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Real Filter Topology Asymptotics Chapter03
variable {a x y : ℝ} {n : ℕ} {f g v : ℝ → ℝ} {E : Set ℝ}

-- 238:12-41 definition TaylorAtMember | (5.49) Includes the zeroth coefficient and one-sided jets.
abbrev definition_5_3_5 := @taylorWithinEval

-- 238:19-39 claim MatchingJet | Each derivative through n at the center is reproduced by the polynomial.
theorem p238_l19 (k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (taylorWithinEval f n E a) a = iteratedDerivWithin k f E a := by
  have e : taylorWithinEval f n E a = fun z =>
      ∑ i ∈ Finset.range (n+1), iteratedDerivWithin i f E a/i.factorial*(z-a)^i := by
    ext z; rw [taylor_within_apply]; apply Finset.sum_congr rfl
    intro i _; simp only [smul_eq_mul]; ring
  rw [e]; exact exercise_5_2_1_corrected a n (fun i => iteratedDerivWithin i f E a) k hk

-- 238:42-239:14 definition TaylorError | (5.50–51) Residual with actual value first.
def p238_l42 (f : ℝ → ℝ) (n : ℕ) (E : Set ℝ) (a x : ℝ) := f x - taylorWithinEval f n E a x

-- 239:15-68 theorem GeneralRemainder | (5.52) Either order of distinct endpoints and arbitrary auxiliary function with nowhere zero interior derivative.
theorem theorem_5_3_2 (hx : a ≠ x) (h : ContDiffOn ℝ n f (uIcc a x))
    (k : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a x)) (uIoo a x))
    (c : ContinuousOn g (uIcc a x)) (d : ∀ t ∈ uIoo a x, HasDerivAt g (v t) t)
    (p : ∀ t ∈ uIoo a x, v t ≠ 0) :
    ∃ t ∈ uIoo a x, p238_l42 f n (uIcc a x) a x =
      ((x-t)^n/n.factorial*(g x-g a)/v t) * iteratedDerivWithin (n+1) f (uIcc a x) t :=
  taylor_mean_remainder hx h k c d p

-- 240:4-9 corollary CauchyRemainder | (5.55) Linear auxiliary function.
theorem corollary_5_3_3_1 (hx : a ≠ x) (h : ContDiffOn ℝ n f (uIcc a x))
    (k : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a x)) (uIoo a x)) :
    ∃ t ∈ uIoo a x, p238_l42 f n (uIcc a x) a x =
      iteratedDerivWithin (n+1) f (uIcc a x) t * (x-t)^n/n.factorial*(x-a) :=
  taylor_mean_remainder_cauchy hx h k

-- 240:10-17 corollary LagrangeRemainder | (5.56) Power auxiliary function and factorial n+1.
theorem corollary_5_3_3_2 (hx : a ≠ x) (h : ContDiffOn ℝ n f (uIcc a x))
    (k : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a x)) (uIoo a x)) :
    ∃ t ∈ uIoo a x, p238_l42 f n (uIcc a x) a x =
      iteratedDerivWithin (n+1) f (uIcc a x) t * (x-a)^(n+1)/(n+1).factorial :=
  taylor_mean_remainder_lagrange hx h k

-- 240:18-45 example ExponentialTaylor | (5.57–59) Maclaurin expansion and Lagrange error with its strict bound off zero.
theorem example_5_3_3 (n : ℕ) (x : ℝ) : HasSum (fun i : ℕ => x^i/i.factorial) (exp x) ∧
    (x ≠ 0 → ∃ t ∈ uIoo 0 x, p238_l42 exp n (uIcc 0 x) 0 x = exp t*x^(n+1)/(n+1).factorial ∧
      |exp t*x^(n+1)/(n+1).factorial| < exp |x| * |x|^(n+1)/(n+1).factorial) := by
  refine ⟨p165_l29 x,fun h => ?_⟩
  obtain ⟨t,p,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h.symm
    (contDiff_exp.contDiffOn (n := (n:WithTop ℕ∞)+1))
  refine ⟨t,p,by simpa [p238_l42,example_5_2_17] using e,?_⟩
  have l : t < |x| := p.2.trans_le (max_le (abs_nonneg _) (le_abs_self _))
  rw [abs_div,abs_mul,abs_pow,abs_of_pos (exp_pos _),abs_of_pos (by positivity : (0:ℝ)<(n+1).factorial)]
  gcongr

-- 241:4-9 example FixedBaseTaylor | Every positive nonunit base.
theorem example_5_3_4 (a x : ℝ) (ha : 0 < a) (hn : a ≠ 1) :
    HasSum (fun i : ℕ => log a^i*x^i/i.factorial) (a^x) := by
  simpa [rpow_def_of_pos ha,mul_pow] using p165_l29 (log a*x)

-- 241:10-32 example SineTaylor | (5.60–61) Odd series and shifted phase remainder.
theorem example_5_3_5 (n : ℕ) (h : x ≠ 0) :
    HasSum (fun i : ℕ => (-1)^i*x^(2*i+1)/(2*i+1).factorial) (sin x) ∧
    ∃ t ∈ uIoo 0 x, p238_l42 sin n (uIcc 0 x) 0 x =
      sin (t+((n+1:ℕ):ℝ)*π/2)*x^(n+1)/(n+1).factorial := by
  refine ⟨p165_l39 x,?_⟩
  simpa only [p238_l42,example_5_2_18,sub_zero,smul_eq_mul] using
    taylor_mean_remainder_lagrange_iteratedDeriv (f := sin) (n := n) h.symm (by fun_prop)

-- 241:33-50 example CosineTaylor | (5.62–63) Even series and shifted phase remainder.
theorem example_5_3_6 (n : ℕ) (h : x ≠ 0) :
    HasSum (fun i : ℕ => (-1)^i*x^(2*i)/(2*i).factorial) (cos x) ∧
    ∃ t ∈ uIoo 0 x, p238_l42 cos n (uIcc 0 x) 0 x =
      cos (t+((n+1:ℕ):ℝ)*π/2)*x^(n+1)/(n+1).factorial := by
  refine ⟨p165_l34 x,?_⟩
  simpa only [p238_l42,example_5_2_19,sub_zero,smul_eq_mul] using
    taylor_mean_remainder_lagrange_iteratedDeriv (f := cos) (n := n) h.symm (by fun_prop)

-- 241:51-65 example HyperbolicSineTaylor | (5.64) Positive odd series.
theorem example_5_3_7 (x : ℝ) :
    HasSum (fun i : ℕ => x^(2*i+1)/(2*i+1).factorial) (sinh x) := Real.hasSum_sinh _

-- 241:57-61 open claim p241_l57 | The even/odd cases for derivative n+1 are interchanged.
-- 241:57-61 counterexample FirstSinhDerivative | At zero the first derivative is one, not zero.
theorem p241_l57_obstruction : deriv sinh 0 ≠ sinh 0 := by simp

-- 241:57-61 correction SinhParity | Even derivative orders reproduce sinh; odd orders give cosh.
theorem p241_l57_corrected (n : ℕ) : iteratedDeriv (2*n) sinh = sinh ∧
    iteratedDeriv (2*n+1) sinh = cosh := ⟨iteratedDeriv_even_sinh n,iteratedDeriv_odd_sinh n⟩

-- 242:4-11 example HyperbolicCosineTaylor | (5.65) Positive even series.
theorem example_5_3_8 (x : ℝ) : HasSum (fun i : ℕ => x^(2*i)/(2*i).factorial) (cosh x) :=
  Real.hasSum_cosh _

-- 242:12-60 example LogTaylor | (5.66,70) Series on the open unit interval.
theorem example_5_3_9 (h : |x| < 1) :
    HasSum (fun i : ℕ => (-1)^i*x^(i+1)/(i+1)) (log (1+x)) := p165_l45 x h

-- 242:21-54 open claim p242_l21 | (5.67) misses a factor 1/(1+ξ); (5.69) need not hold for negative x near −1.
-- 242:21-54 counterexample NegativeLogError | At x=e⁻³−1 the degree-one error already exceeds |x|².
theorem p242_l21_obstruction : let x := exp (-3)-1
    |x| < 1 ∧ |log (1+x)-x| > |x|^2 := by
  intro x
  have p : -1 < x := by unfold x; linarith [exp_pos (-3)]
  have q : x < 0 := by unfold x; linarith [exp_lt_one_iff.mpr (by norm_num : (-3:ℝ)<0)]
  have e : log (1+x) = -3 := by simp [x]
  rw [e,abs_of_neg q,abs_of_neg (show -3-x < 0 by linarith)]
  constructor <;> nlinarith

-- Equation (5.68), reused for the Cauchy remainder in Example 10.
private lemma cauchyFraction (h : |x| < 1) (k : y ∈ uIoo 0 x) :
    1-|x| ≤ 1+y ∧ |(x-y)/(1+y)| ≤ |x| := by
  have e : |x-y| = |x|-|y| := by
    change min (0:ℝ) x < y ∧ y < max (0:ℝ) x at k
    rcases le_total 0 x with u|u
    · rw [min_eq_left u,max_eq_right u] at k
      rw [abs_of_pos (sub_pos.mpr k.2),abs_of_nonneg u,abs_of_pos k.1]
    rw [min_eq_right u,max_eq_left u] at k
    rw [abs_of_neg (sub_neg.mpr k.1),abs_of_nonpos u,abs_of_neg k.2]; ring
  have p := (abs_nonneg (x-y)).trans_eq e
  have r : 0 < 1+y := by linarith [neg_abs_le y]
  refine ⟨by linarith [neg_abs_le y],?_⟩
  rw [abs_div,e,abs_of_pos r,div_le_iff₀ r]
  nlinarith [neg_abs_le y,abs_nonneg y,abs_nonneg x]

-- 242:21-54 correction LogCauchyFactor | The correct denominator is the (n+1)st power; for fixed x the extra factor is bounded.
theorem p242_l21_corrected (h : |x| < 1) (k : y ∈ uIoo 0 x) (n : ℕ) :
    |x*((x-y)/(1+y))^n/(1+y)| ≤ |x|^(n+1)/(1-|x|) := by
  obtain ⟨d,s⟩ := cauchyFraction h k
  have r := (sub_pos.mpr h).trans_le d
  rw [abs_div,abs_mul,abs_pow,abs_of_pos r,pow_succ',div_le_div_iff₀ r (sub_pos.mpr h)]
  gcongr

-- 242:57-60 claim LogSeriesExterior | Bernoulli's inequality keeps the terms bounded away from zero, excluding even ordered convergence.
theorem p242_l57 (h : 1 < |x|) :
    let u := fun i : ℕ => (-1:ℝ)^i*x^(i+1)/(i+1)
    ¬ Tendsto u atTop (𝓝 0) ∧
    ¬ ∃ y : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 y) := by
  intro u
  have b (n : ℕ) : 1+n*(|x|-1) ≤ |x|^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (abs_nonneg x),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (|x|-1))]
  have k : ¬ Tendsto u atTop (𝓝 0) := by
    intro v
    have p : |x|-1 ≤ |(0:ℝ)| := by
      apply ge_of_tendsto v.abs
      refine Eventually.of_forall fun n => ?_
      simp only [u,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      rw [le_div_iff₀ (by positivity)]
      have t := b (n+1)
      rw [Nat.cast_succ] at t
      linarith
    rw [abs_zero] at p; linarith
  refine ⟨k,?_⟩
  rintro ⟨y,hy⟩
  apply k
  simpa [Function.comp_def,Finset.sum_range_succ] using
    (hy.comp (tendsto_add_atTop_nat 1)).sub hy

private lemma newtonRatio (a x : ℝ) :
    Tendsto (fun n : ℕ => |((a-(n:ℝ))/(n+1))*x|) atTop (𝓝 |x|) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := ((((tendsto_const_nhds (x := a+1)).div_atTop t).sub_const 1).mul_const x).abs
  simp only [zero_sub,neg_mul,one_mul,abs_neg] at h
  apply h.congr'
  filter_upwards with n
  congr 2
  field_simp
  ring

-- The majorant omits the intermediate point in (5.73). Its step
-- multiplier tends to |x| even if a factor eventually vanishes.
private def binomialBound (a x : ℝ) (n : ℕ) :=
  |falling a (n+1)| / n.factorial * |x|^(n+1)

private lemma boundZero (a : ℝ) (h : |x| < 1) :
    Tendsto (binomialBound a x) atTop (𝓝 0) := by
  obtain ⟨q,hq,q1⟩ := exists_between h
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le q1
  have L := (newtonRatio (a-1) x).eventually (gt_mem_nhds hq)
  filter_upwards [L] with n hn
  have step : binomialBound a x (n+1) =
      |((a-1-(n:ℝ))/(n+1))*x| * binomialBound a x n := by
    have e : falling a (n+1+1) = falling a (n+1) * (a-↑(n+1:ℕ)) :=
      Finset.prod_range_succ _ _
    unfold binomialBound
    rw [e,abs_mul,Nat.factorial_succ,pow_succ _ (n+1),abs_mul,abs_div]
    push_cast
    rw [abs_of_pos (show 0 < (n:ℝ)+1 by positivity),show a-1-n = a-(n+1) by ring]
    field_simp
  rw [step,norm_mul,Real.norm_eq_abs,abs_abs]
  exact mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _)

private lemma basePos (h : |x| < 1) (hy : y ∈ uIcc 0 x) : 0 < 1+y := by
  have l : -1 < min (0:ℝ) x := lt_min (by norm_num) (abs_lt.mp h).1
  linarith [l.trans_le hy.1]

-- 243:4–36 Insert the displacement from zero in (5.55). Extracting
-- (1+ξ)^(a−1) leaves the same fraction as in (5.68).
theorem binomialCauchy (a : ℝ) (h : |x| < 1) (ne : x ≠ 0) (n : ℕ) :
    ∃ ξ ∈ uIoo 0 x,
      (1+x)^a - ∑ i ∈ Finset.range (n+1), falling a i*x^i/i.factorial =
        falling a (n+1) / n.factorial * (1+ξ)^(a-1) * ((x-ξ)/(1+ξ))^n * x := by
  let E := uIcc 0 x
  let f (t : ℝ) := (1+t)^a
  have cd (j : ℕ) (t : ℝ) (ht : t ∈ E) : ContDiffAt ℝ j f t :=
    (Real.contDiffAt_rpow_const_of_ne (p := a) (basePos h ht).ne').comp t
      (show ContDiffAt ℝ j (fun z : ℝ => 1+z) t by fun_prop)
  have H (j : ℕ) : ContDiffOn ℝ j f E := fun t ht => (cd j t ht).contDiffWithinAt
  have uq := uniqueDiffOn_uIcc ne.symm
  have ev (j : ℕ) (t : ℝ) (ht : t ∈ E) :
      iteratedDerivWithin j f E t = falling a j * (1+t)^(a-j) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv uq (cd j t ht) ht]
    exact example_5_2_20 j a 1 t (basePos h ht)
  have diff := (H (n+1)).differentiableOn_iteratedDerivWithin (m := n)
    (by norm_cast; omega) uq
  obtain ⟨ξ,hξ,err⟩ := corollary_5_3_3_1 ne.symm (H n) (diff.mono uIoo_subset_uIcc_self)
  have mem : ξ ∈ E := uIoo_subset_uIcc_self hξ
  have poly : taylorWithinEval f n E 0 x =
      ∑ i ∈ Finset.range (n+1), falling a i*x^i/i.factorial := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [ev i 0 left_mem_uIcc]
    simp [smul_eq_mul]
    ring
  refine ⟨ξ,hξ,?_⟩
  change f x - _ = _
  rw [← poly,← p238_l42,err,ev _ ξ mem,sub_zero]
  rw [Nat.cast_succ,show a-((n:ℝ)+1) = a-1-n by ring,
    Real.rpow_sub_natCast (basePos h mem).ne',div_pow]
  ring

-- The maximum on the closed segment works for every possible ξ. It is
-- independent of n, which is essential when comparing successive bounds.
theorem p243_l04 (a : ℝ) (h : |x| < 1) :
    Tendsto (fun n : ℕ => (1+x)^a -
      ∑ i ∈ Finset.range (n+1), falling a i*x^i/i.factorial) atTop (𝓝 0) := by
  by_cases z : x = 0
  · subst x
    simp [Finset.sum_range_succ',falling]
  have c : ContinuousOn (fun t => (1+t)^(a-1)) (uIcc 0 x) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun t ht => .inl (basePos h ht).ne')
  obtain ⟨b,hb,maxb⟩ := isCompact_uIcc.exists_isMaxOn ⟨0,left_mem_uIcc⟩ c
  have T := (boundZero a h).mul_const ((1+b)^(a-1))
  rw [zero_mul] at T
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
    (Eventually.of_forall fun _ => abs_nonneg _)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨ξ,k,err⟩ := binomialCauchy a h z n
  have mem := uIoo_subset_uIcc_self k
  have q : (1+ξ)^(a-1) ≤ (1+b)^(a-1) := maxb mem
  have p := Real.rpow_pos_of_pos (basePos h mem) (a-1)
  simp only [err,abs_mul,abs_pow,abs_div,abs_of_pos p,
    abs_of_pos (by positivity : 0 < (n.factorial:ℝ)),binomialBound]
  calc
    _ ≤ |falling a (n+1)| / n.factorial * (1+b)^(a-1) * |x|^n * |x| := by
      have : 0 < (1+b)^(a-1) := p.trans_le q
      have r := (cauchyFraction h k).2
      rw [abs_div] at r
      gcongr
    _ = _ := by rw [pow_succ]; ring

abbrev BinomialRemainderLimit := @p243_l04

-- 242:61–243:37 Example 10. Recover the sum from the Cauchy remainder.
theorem example_5_3_10 (a : ℝ) (h : |x| < 1) :
    HasSum (fun i : ℕ => falling a i*x^i/i.factorial) ((1+x)^a) := by
  let u (i : ℕ) := falling a i*x^i/i.factorial
  obtain ⟨q,hq,q1⟩ := exists_between h
  have S : Summable u := by
    apply summable_of_ratio_norm_eventually_le q1
    filter_upwards [(newtonRatio a x).eventually (gt_mem_nhds hq)] with n hn
    have step : u (n+1) = ((a-(n:ℝ))/(n+1)*x) * u n := by
      have e : falling a (n+1) = falling a n * (a-n) := Finset.prod_range_succ _ _
      unfold u
      rw [e,pow_succ,Nat.factorial_succ]
      push_cast
      field_simp
    rw [step,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _)
  have e := tendsto_nhds_unique
    (S.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (show Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n+1), u i) atTop (𝓝 ((1+x)^a)) by
      simpa [u] using (p243_l04 a h).const_sub ((1+x)^a))
  rw [← e]
  exact S.hasSum

-- 243:38–43 A nonterminating expansion has no zero coefficient, so the
-- quotient used in d'Alembert's test is defined at every exterior point.
theorem p243_l38 (a : ℝ) (ha : ∀ k : ℕ, a ≠ k) (h : 1 < |x|) :
    let u := fun n : ℕ => falling a n*x^n/n.factorial
    Tendsto (ratio u) atTop (𝓝 |x|) ∧ ¬ conv u := by
  intro u
  have L : Tendsto (ratio u) atTop (𝓝 |x|) := by
    apply (newtonRatio a x).congr'
    filter_upwards with n
    have nz : falling a n ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ha i)
    have nx : x ≠ 0 := abs_pos.mp (lt_trans zero_lt_one h)
    have step : falling a (n+1) = falling a n * (a-n) := Finset.prod_range_succ _ _
    unfold ratio u
    rw [step,pow_succ,Nat.factorial_succ]
    push_cast
    congr 1
    field_simp
  exact ⟨L,corollary_3_1_10_b L h⟩

abbrev NonterminatingBinomialExterior := @p243_l38

-- 243:44-81 claim TerminatingNewton | (5.75) Nonnegative integer exponent terminates for every real input.
theorem p243_l44 (x : ℝ) (n : ℕ) :
    (1+x)^n = ∑ i ∈ Finset.range (n+1), x^i*n.choose i := by
  simpa [add_comm] using add_pow x 1 n

-- 243:82-87 definition TaylorSeries | Unsummed Taylor terms; the definition asserts neither convergence nor equality.
def definition_5_3_6 (f : ℝ → ℝ) (a x : ℝ) (n : ℕ) :=
  iteratedDeriv n f a / n.factorial * (x-a)^n

-- 244:4–7 See Chapter05.PrescribedDerivatives for the construction and zero-radius example.

-- 244:8-22 counterexample FlatTaylorFailure | All Taylor terms vanish at every evaluation point, although the generating function is positive off the center.
theorem p244_l08 (x : ℝ) :
    HasSum (definition_5_3_6 flat 0 x) 0 ∧ (x ≠ 0 → 0 < flat x) := by
  constructor
  · rw [show definition_5_3_6 flat 0 x = fun _ => 0 by
      funext n; simp [definition_5_3_6,exercise_5_2_2_c]]
    exact hasSum_zero
  intro hx
  exact expNegInvGlue.pos_of_pos (sq_pos_of_ne_zero hx)

-- Discard one highest-order term, then iterate down to the requested degree.
private lemma truncatePeano (c : ℕ → ℝ)
    (h : (fun x => f x - ∑ i ∈ Finset.range (n+1), c i * (x-a)^i)
      =o[approach E a] (fun x => (x-a)^n)) (k : ℕ) (hk : k ≤ n) :
    (fun x => f x - ∑ i ∈ Finset.range (k+1), c i * (x-a)^i)
      =o[approach E a] (fun x => (x-a)^k) := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; exact h
  | succ n ih =>
    rcases hk.eq_or_lt with rfl | lt
    · exact h
    apply ih _ (Nat.le_of_lt_succ lt)
    have ht : Tendsto (fun x => x-a) (approach E a) (𝓝 0) := by
      have hid : Tendsto id (approach E a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.sub_const a
    have hp : (fun x => (x-a)^(n+1)) =o[approach E a] (fun x => (x-a)^n) :=
      (isLittleO_pow_pow (Nat.lt_succ_self n)).comp_tendsto ht
    simpa only [Finset.sum_range_succ, ← sub_sub, sub_add_cancel] using
      (h.trans hp).add (hp.const_mul_left (c (n+1)))

-- 244:22-62 proposition UniquePeanoCoefficients | Extract each coefficient on the deleted domain.
theorem proposition_5_3_3 (ha : accum E a) (c d : ℕ → ℝ)
    (hc : (fun x => f x - ∑ i ∈ Finset.range (n+1), c i * (x-a)^i)
      =o[approach E a] (fun x => (x-a)^n))
    (hd : (fun x => f x - ∑ i ∈ Finset.range (n+1), d i * (x-a)^i)
      =o[approach E a] (fun x => (x-a)^n)) :
    ∀ k ≤ n, c k = d k := by
  letI : (approach E a).NeBot := ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let P (x : ℝ) := ∑ i ∈ Finset.range k, c i * (x-a)^i
    have eq (x) : P x = ∑ i ∈ Finset.range k, d i * (x-a)^i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega)]
    apply tendsto_nhds_unique (p200_l13 (f := f) (E := E) (a := a) k P (c := c k) ?_)
      (p200_l13 k P (c := d k) ?_)
    · simpa only [P, Finset.sum_range_succ, ← sub_sub] using truncatePeano c hc k hk
    · simp_rw [eq]
      simpa only [Finset.sum_range_succ, ← sub_sub] using truncatePeano d hd k hk

-- 245:25-246:18 lemma VanishingJetEstimate | The final derivative is needed only at the center.
theorem lemma_5_3_2 (hs : Convex ℝ E) (ha : a ∈ E) (F : ℕ → ℝ → ℝ)
    (hz : ∀ i ≤ n+1, F i a = 0)
    (hd : ∀ i < n, ∀ᶠ x in 𝓝[E] a, HasDerivWithinAt (F i) (F (i+1) x) E x)
    (ht : HasDerivWithinAt (F n) (F (n+1) a) E a) :
    F 0 =o[𝓝[E] a] (fun x => (x-a)^(n+1)) := by
  induction n generalizing F with
  | zero =>
    simpa only [hz 0 (by omega), hz 1 (by omega), smul_zero, sub_zero, Nat.zero_add, pow_one] using
      hasDerivWithinAt_iff_isLittleO.mp ht
  | succ n ih =>
    have h1 : F 1 =o[𝓝[E] a] (fun x => (x-a)^(n+1)) :=
      ih (fun i => F (i+1)) (fun i hi => hz _ (by omega)) (fun i hi => hd _ (by omega)) ht
    obtain ⟨r,hr,hder⟩ := Metric.mem_nhdsWithin_iff.mp (hd 0 (Nat.succ_pos n))
    have he : 𝓝[Metric.ball a r ∩ E] a = 𝓝[E] a :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr))
    rw [← he] at h1 ⊢
    have hl := ((convex_ball a r).inter hs).isLittleO_pow_succ_real
      ⟨Metric.mem_ball_self hr, ha⟩
      (f := F 0) (fun x hx => (hder hx).mono inter_subset_right) h1
    simpa only [hz 0 (by omega), sub_zero] using hl

-- 245:4-24 proposition EndpointPeano | Taylor expansion without continuity of the highest derivative.
theorem proposition_5_3_4 (hs : Convex ℝ E) (ha : a ∈ E)
    (hd : ∀ i < n, ∀ᶠ x in 𝓝[E] a, DifferentiableWithinAt ℝ (iteratedDerivWithin i f E) E x)
    (ht : DifferentiableWithinAt ℝ (iteratedDerivWithin n f E) E a) :
    (fun x => p238_l42 f (n+1) E a x) =o[𝓝[E] a] (fun x => (x-a)^(n+1)) := by
  let F (i : ℕ) (x : ℝ) := p238_l42 (iteratedDerivWithin i f E) (n+1-i) E a x
  have step (i : ℕ) (hi : i ≤ n) (x : ℝ)
      (h : DifferentiableWithinAt ℝ (iteratedDerivWithin i f E) E x) :
      HasDerivWithinAt (F i) (F (i+1) x) E x := by
    unfold F p238_l42
    rw [show n+1-i = n-i+1 by omega, show n+1-(i+1) = n-i by omega,
      iteratedDerivWithin_succ]
    exact h.hasDerivWithinAt.sub
      (hasDerivAt_taylorWithinEval_succ _ _).hasDerivWithinAt
  have h := lemma_5_3_2 (n := n) hs ha F
    (by intros; simp [F,p238_l42,taylorWithinEval_self])
    (fun i hi => (hd i hi).mono (fun x hx => step i hi.le x hx)) (step n le_rfl a ht)
  simpa only [F, iteratedDerivWithin_zero, Nat.sub_zero] using h

-- 246:20-247:18 claim PeanoContinuousCase | Relative little-oh form on convex domains for Cⁿ data.
theorem p246_l20 (h : Convex ℝ E) (k : a ∈ E) (c : ContDiffOn ℝ n f E) :
    (fun x => p238_l42 f n E a x) =o[𝓝[E] a] (fun x => (x-a)^n) := taylor_isLittleO h k c

-- 246:45-56 open claim p246_l45 | (5.79) read alone omits endpoint continuity. A function zero up to the right endpoint and one there has zero interior rates.
-- 246:45-56 counterexample MissingEndpointValue | The order-zero formula fails for the terminal jump.
theorem p246_l45_obstruction : let g := fun x : ℝ => if x < 1 then (0:ℝ) else 1
    g 1-g 0 = 1 ∧ ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g 0 t := by
  intro g
  refine ⟨by norm_num [g],fun t ht => (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_⟩
  filter_upwards [gt_mem_nhds ht.2] with z hz using if_pos hz

-- 247:19-33 claim NextPowerBound | The intermediate-point derivative bound gives order n+1 with its factorial.
theorem p247_l19 {M : ℝ} (hx : a ≠ x) (h : ContDiffOn ℝ n f (uIcc a x))
    (k : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a x)) (uIoo a x))
    (p : ∀ t ∈ uIoo a x, |iteratedDerivWithin (n+1) f (uIcc a x) t| ≤ M) :
    |p238_l42 f n (uIcc a x) a x| ≤ M*|x-a|^(n+1)/(n+1).factorial := by
  obtain ⟨t,ht,e⟩ := corollary_5_3_3_2 hx h k
  rw [e,abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ)<(n+1).factorial)]
  gcongr; exact p t ht

-- 247:34-91 table HyperbolicTruncations | Even/odd truncations supplement the five Chapter 3 asymptotic formulas.
theorem p247_l34 (n : ℕ) :
    (fun x => cosh x-∑ i ∈ Finset.range (n+1), x^(2*i)/(2*i).factorial)
      =O[𝓝 0] (fun x => x^(2*n+2)) ∧
    (fun x => sinh x-∑ i ∈ Finset.range (n+1), x^(2*i+1)/(2*i+1).factorial)
      =O[𝓝 0] (fun x => x^(2*n+3)) := by
  constructor
  · simpa [monomial,div_eq_mul_inv,mul_comm,Nat.mul_add,Nat.add_mul] using
      tailBound (c := fun i => ((2*i).factorial:ℝ)⁻¹) (d := fun i => 2*i)
        (F := cosh) (by intro i j h; dsimp only; omega)
        (fun x _ => by simpa [show monomial = (fun c d x n => c n * x ^ d n) from rfl,div_eq_mul_inv,mul_comm] using example_5_3_8 x) (n+1)
  simpa [monomial,div_eq_mul_inv,mul_comm,Nat.mul_add,Nat.add_mul,add_assoc] using
    tailBound (c := fun i => ((2*i+1).factorial:ℝ)⁻¹) (d := fun i => 2*i+1)
      (F := sinh) (by intro i j h; dsimp only; omega)
      (fun x _ => by simpa [show monomial = (fun c d x n => c n * x ^ d n) from rfl,div_eq_mul_inv,mul_comm] using example_5_3_7 x) (n+1)

abbrev TaylorAtMember := @definition_5_3_5
abbrev MatchingJet := @p238_l19
abbrev TaylorError := @p238_l42
abbrev GeneralRemainder := @theorem_5_3_2
abbrev CauchyRemainder := @corollary_5_3_3_1
abbrev LagrangeRemainder := @corollary_5_3_3_2
abbrev ExponentialTaylor := @example_5_3_3
abbrev FixedBaseTaylor := @example_5_3_4
abbrev SineTaylor := @example_5_3_5
abbrev CosineTaylor := @example_5_3_6
abbrev HyperbolicSineTaylor := @example_5_3_7
abbrev FirstSinhDerivative := @p241_l57_obstruction
abbrev SinhParity := @p241_l57_corrected
abbrev HyperbolicCosineTaylor := @example_5_3_8
abbrev LogTaylor := @example_5_3_9
abbrev NegativeLogError := @p242_l21_obstruction
abbrev LogCauchyFactor := @p242_l21_corrected
abbrev LogSeriesExterior := @p242_l57
abbrev BinomialTaylor := @example_5_3_10
abbrev TerminatingNewton := @p243_l44
abbrev TaylorSeries := @definition_5_3_6
abbrev FlatTaylorFailure := @p244_l08
abbrev UniquePeanoCoefficients := @proposition_5_3_3
abbrev VanishingJetEstimate := @lemma_5_3_2
abbrev EndpointPeano := @proposition_5_3_4
abbrev PeanoContinuousCase := @p246_l20
abbrev MissingEndpointValue := @p246_l45_obstruction
abbrev NextPowerBound := @p247_l19
abbrev HyperbolicTruncations := @p247_l34

end
end Zorich.MathematicalAnalysis1.Chapter05
