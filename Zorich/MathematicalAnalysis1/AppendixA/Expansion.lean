import Zorich.MathematicalAnalysis1.AppendixA.Increments
import Zorich.MathematicalAnalysis1.AppendixA.Table
import Zorich.MathematicalAnalysis1.Chapter05.Taylor
import Zorich.MathematicalAnalysis1.Chapter03.Series
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Taylor

namespace Zorich.MathematicalAnalysis1.AppendixA
noncomputable section
open Asymptotics Filter Topology Set Real
open Chapter03 (falling sums part)

variable {f : ℝ → ℝ} {a : ℝ} {n : ℕ}

-- (A.7) displays the value rather than the increment.
theorem p584_l63 :
    HasDerivAt f (deriv f a) a ↔
      (fun h => f (a+h) - (f a + deriv f a*h)) =o[𝓝 0] fun h => h := by
  simpa only [Chapter05.p198_l12, sub_add_eq_sub_sub] using
    (p583_l31 (f := f) (x := a) (d := deriv f a)).1
abbrev FirstOrderValueExpansion := @p584_l63

-- The last differentiation is needed only at a. No continuity of the
-- highest derivative is required. For the induction, work on a ball where
-- the first differentiation is available and integrate the small error.
private lemma pointPeano (n : ℕ)
    (atCenter : ∀ j ≤ n, DifferentiableAt ℝ (iteratedDeriv j f) a)
    (near : ∀ j < n, ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv j f) y) :
    (fun y => f y - taylorWithinEval f (n+1) univ a y) =o[𝓝 a]
      (fun y => (y-a)^(n+1)) := by
  induction n generalizing f with
  | zero =>
    have h : DifferentiableAt ℝ f a := by simpa using atCenter 0 le_rfl
    have first (y) : taylorWithinEval f (0+1) univ a y = f a + (y-a) • deriv f a := by
      rw [taylorWithinEval_succ]
      simp
    simpa only [first, sub_add_eq_sub_sub, Nat.zero_add,pow_one] using h.hasDerivAt.isLittleO
  | succ n ih =>
    have e := ih (f := deriv f)
      (fun j hj => by simpa only [iteratedDeriv_succ'] using atCenter (j+1) (Nat.succ_le_succ hj))
      (fun j hj => by simpa only [iteratedDeriv_succ'] using near (j+1) (Nat.succ_lt_succ hj))
    have h : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y := by
      simpa using near 0 (Nat.succ_pos n)
    obtain ⟨r, hr, hd⟩ := Metric.mem_nhds_iff.mp h
    have b : Metric.ball a r ∈ 𝓝 a := Metric.ball_mem_nhds _ hr
    have d (y) (hy : y ∈ Metric.ball a r) :
        HasDerivWithinAt (fun z => f z - taylorWithinEval f (n+1+1) univ a z)
          (deriv f y - taylorWithinEval (deriv f) (n+1) univ a y) (Metric.ball a r) y := by
      have hy' : DifferentiableAt ℝ f y := hd hy
      have p := hasDerivAt_taylorWithinEval_succ (s := (univ : Set ℝ))
        (x₀ := a) (x := y) f (n+1)
      rw [derivWithin_univ] at p
      exact (hy'.hasDerivAt.sub p).hasDerivWithinAt
    have u := (convex_ball a r).isLittleO_pow_succ_real (Metric.mem_ball_self hr) d
      (e.mono nhdsWithin_le_nhds)
    rw [nhdsWithin_eq_nhds.mpr b] at u
    simpa only [taylorWithinEval_self, sub_self, sub_zero] using u

-- (A.8) The order is n+1 so that the display starts with a first derivative.
theorem p585_l04
    (atCenter : ∀ j ≤ n, DifferentiableAt ℝ (iteratedDeriv j f) a)
    (near : ∀ j < n, ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv j f) y) :
    (fun h => f (a+h) - ∑ j ∈ Finset.range (n+2),
      iteratedDeriv j f a / j.factorial * h^j) =o[𝓝 0] fun h => h^(n+1) := by
  have tr : Tendsto (fun h : ℝ => a+h) (𝓝 0) (𝓝 a) := by
    simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun h : ℝ => a+h)).tendsto 0
  have e (h : ℝ) : taylorWithinEval f (n+1) univ a (a+h) =
      ∑ j ∈ Finset.range (n+2), iteratedDeriv j f a / j.factorial * h^j := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]
    ring
  simpa only [Function.comp_def, e, add_sub_cancel_left] using
    (pointPeano n atCenter near).comp_tendsto tr
abbrev LocalPeanoExpansion := @p585_l04

theorem p585_l12
    (atCenter : ∀ j ≤ n, DifferentiableAt ℝ (iteratedDeriv j f) 0)
    (near : ∀ j < n, ∀ᶠ y in 𝓝 (0:ℝ), DifferentiableAt ℝ (iteratedDeriv j f) y) :
    (fun x => f x - ∑ j ∈ Finset.range (n+2),
      iteratedDeriv j f 0 / j.factorial * x^j) =o[𝓝 0] fun x => x^(n+1) := by
  simpa only [zero_add] using p585_l04 atCenter near
abbrev LocalMaclaurinExpansion := @p585_l12

theorem p585_l21 (α : ℝ) (n : ℕ) :
    (fun x : ℝ => (1+x)^α - ∑ j ∈ Finset.range (n+1),
      falling α j * x^j / j.factorial) =o[𝓝 0] fun x => x^n :=
  Chapter03.p165_l102 (Nat.lt_succ_self n) (Chapter03.p165_l92 α n)
abbrev BinomialPeanoExpansion := @p585_l21

-- A fixed x and increasing order: this is a different limit from (A.9).
theorem p585_l32 (f : ℝ → ℝ) (x : ℝ) :
    sums (Chapter05.definition_5_3_6 f 0 x) (f x) ↔
    Tendsto (fun n : ℕ => f x - taylorWithinEval f n univ 0 x) atTop (𝓝 0) := by
  let u := Chapter05.definition_5_3_6 f 0 x
  have e (n) : taylorWithinEval f n univ 0 x = part u (n+1) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, iteratedDerivWithin_univ]
    unfold u Chapter05.definition_5_3_6
    ring
  simp_rw [e]
  constructor
  · intro h
    have l : Tendsto (fun n => part u (n+1)) atTop (𝓝 (f x)) :=
      (tendsto_add_atTop_iff_nat (f := part u) 1).mpr h
    simpa using (tendsto_const_nhds (x := f x)).sub l
  · intro h
    apply (tendsto_add_atTop_iff_nat (f := part u) 1).mp
    simpa using (tendsto_const_nhds (x := f x)).sub h
abbrev VanishingTaylorTailCriterion := @p585_l32

-- Interpreting the unparenthesized denominator as 2·(k!) already
-- disagrees with the fourth Taylor coefficient.
theorem p585_l42_obstruction :
    iteratedDeriv 4 cos 0 / (Nat.factorial 4 : ℝ) ≠
      (-1:ℝ)^2 / (2 * (Nat.factorial 2 : ℝ)) := by
  rw [show iteratedDeriv 4 cos 0 = (-1:ℝ)^2 from (problem_a_4_4_cos 2).1]
  norm_num [Nat.factorial]
abbrev CosineFourthCoefficientMismatch := @p585_l42_obstruction

-- An ordered prefix is represented by an actual polynomial, not just a list
-- of values computed for the particular evaluation point.
open Polynomial in
def prefixPolynomial (c : ℕ → ℝ) (d : ℕ → ℕ) (N : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range N, monomial (d i) (c i)

theorem p585_l50 (c : ℕ → ℝ) (d : ℕ → ℕ) (f : ℝ → ℝ)
    (h : ∀ x, HasSum (fun i => c i * x^(d i)) (f x)) :
    (∀ N x, (prefixPolynomial c d N).eval x = ∑ i ∈ Finset.range N, c i*x^(d i)) ∧
      ∀ x, Tendsto (fun N => (prefixPolynomial c d N).eval x) atTop (𝓝 (f x)) := by
  have e (N : ℕ) (x : ℝ) :
      (prefixPolynomial c d N).eval x = ∑ i ∈ Finset.range N, c i*x^(d i) := by
    simp only [prefixPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact ⟨e, fun x => (h x).tendsto_sum_nat.congr fun N => (e N x).symm⟩
abbrev PolynomialPrefixApproximation := @p585_l50

theorem p585_l42_corrected (x : ℝ) :
    Tendsto (fun N => (prefixPolynomial
      (fun k => (-1:ℝ)^k / (2*k).factorial) (fun k => 2*k) N).eval x) atTop (𝓝 (cos x)) :=
  (p585_l50 (fun k => (-1:ℝ)^k / (2*k).factorial) (fun k => 2*k) cos (fun y => by
    simpa only [div_mul_eq_mul_div] using Chapter03.p165_l34 y)).2 x
abbrev CosineEvenFactorialPrefixes := @p585_l42_corrected

theorem p585_l53 (x : ℝ) :
    Tendsto (fun N => (prefixPolynomial
      (fun k => 1 / (k.factorial : ℝ)) id N).eval x) atTop (𝓝 (exp x)) ∧
    Tendsto (fun N => (prefixPolynomial
      (fun k => (-1:ℝ)^k / (2*k+1).factorial) (fun k => 2*k+1) N).eval x)
      atTop (𝓝 (sin x)) := by
  refine ⟨(p585_l50 (fun k => 1 / (k.factorial : ℝ)) id exp ?_).2 x,
    (p585_l50 (fun k => (-1:ℝ)^k / (2*k+1).factorial) (fun k => 2*k+1) sin ?_).2 x⟩
  · intro y
    simpa only [id_eq, div_mul_eq_mul_div, one_mul] using Chapter03.p165_l29 y
  · intro y
    simpa only [div_mul_eq_mul_div] using Chapter03.p165_l39 y
abbrev ExponentialAndSinePolynomialLimits := @p585_l53

end
end Zorich.MathematicalAnalysis1.AppendixA
