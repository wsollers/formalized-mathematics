import Zorich.MathematicalAnalysis1.AppendixD.Numbers
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.MeanValue

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Finset intervalIntegral

abbrev p593_l37 := bernoulliFun
abbrev RealBernoulliPolynomial := @p593_l37

theorem p593_l38 (P : ℕ → ℝ → ℝ) :
    P = bernoulliFun ↔ (∀ x, P 0 x = 1) ∧
      (∀ n x, HasDerivAt (P (n+1)) (((n : ℝ)+1)*P n x) x) ∧
      (∀ n, (∫ x in (0 : ℝ)..1, P (n+1) x) = 0) := by
  constructor
  · rintro rfl
    exact ⟨bernoulliFun_zero, fun n x => by simpa using hasDerivAt_bernoulliFun (n+1) x,
      fun n => integral_bernoulliFun_eq_zero (Nat.succ_ne_zero n)⟩
  rintro ⟨hz, hd, hi⟩
  funext n
  induction n with
  | zero => exact funext fun x => (hz x).trans (bernoulliFun_zero x).symm
  | succ n ih =>
    have d (x : ℝ) : HasDerivAt (P (n+1) - bernoulliFun (n+1)) 0 x := by
      simpa [ih] using (hd n x).sub (hasDerivAt_bernoulliFun (n+1) x)
    funext x
    have ec := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv)
    have e : P (n+1) - bernoulliFun (n+1) = fun _ => P (n+1) x - bernoulliFun (n+1) x :=
      funext fun t => ec t x
    have a := congrArg (fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t) e
    have c : Continuous (P (n+1)) := continuous_iff_continuousAt.mpr fun t => (hd n t).continuousAt
    simp only [Pi.sub_apply, integral_sub (c.intervalIntegrable _ _)
      (intervalIntegrable_bernoulliFun _ _ _), hi, integral_bernoulliFun_eq_zero
      (Nat.succ_ne_zero n), integral_const, smul_eq_mul] at a
    linarith
abbrev MeanNormalizedAppellFamily := @p593_l38

abbrev p593_l42 := @Polynomial.bernoulli_generating_function
abbrev PolynomialGeneratingIdentity := @p593_l42

theorem p593_l43 (x : ℂ) {z : ℂ} (hz : ‖z‖ < 1/2) :
    HasSum (fun n : ℕ => Polynomial.aeval x (Polynomial.bernoulli n) / (n.factorial : ℂ) * z^n)
      ((if z = 0 then 1 else z / (Complex.exp z - 1)) * Complex.exp (x*z)) := by
  have e := Chapter05.p292_l71 (x*z)
  have p := hasSum_sum_range_mul_of_summable_norm e.summable.norm (summableB hz)
  rw [e.tsum_eq, (p593_l23 hz).tsum_eq, mul_comm (Complex.exp (x*z))] at p
  convert! p using 1
  funext n
  rw [Polynomial.bernoulli_def, map_sum, sum_div, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have le := mem_range_succ_iff.mp hk
  have a : (n.choose k : ℂ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have b : z^n = z^k * z^(n-k) := by rw [← pow_add, Nat.add_sub_of_le le]
  rw [Polynomial.aeval_monomial, b, mul_pow, coeffB]
  simp only [map_mul, map_natCast, eq_ratCast, Rat.cast_mul, Rat.cast_natCast]
  have ne (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [ne]
  rw [← a]
  ring
abbrev LocalPolynomialSeries := @p593_l43

theorem p593_l48 (n : ℕ) (x : ℝ) :
    bernoulliFun n x = ∑ k ∈ range (n+1),
      (bernoulli (n-k) : ℝ) * n.choose k * x^k := by
  simp [bernoulliFun, Polynomial.eval_map_algebraMap, Polynomial.bernoulli_def,
    Polynomial.aeval_monomial]
abbrev AppellBinomialExpansion := @p593_l48

lemma differenceB (n : ℕ) (x : ℝ) :
    bernoulliFun (n+1) (x+1) - bernoulliFun (n+1) x = (n+1 : ℝ)*x^n := by
  have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X (n+1))
  simp [Polynomial.aeval_comp, nsmul_eq_mul] at h
  simp only [bernoulliFun, Polynomial.eval_map_algebraMap, add_comm x 1]
  exact sub_eq_iff_eq_add'.mpr h

private abbrev Δ := fwdDiff (1 : ℝ) (G := ℝ)

private lemma product_diff (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    Δ^[m+1] (fun t => t*g t) x =
      x * Δ^[m+1] g x + (m+1 : ℝ) * Δ^[m] g (x+1) := by
  induction m generalizing x with
  | zero => simp [Δ, fwdDiff]; ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Δ (m+1) g]
    change Δ^[m+1] _ (x+1) - Δ^[m+1] _ x = _
    rw [ih, ih, Nat.cast_succ]
    have a := Function.iterate_succ_apply' Δ m g
    rw [a]; simp only [Δ, fwdDiff]; ring

-- The logarithm of the shift terminates on polynomials. Commuting with
-- multiplication by x leaves just the ordinary product rule.
private def logShift (N : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  ∑ m ∈ range N, (-1 : ℝ)^m / (m+1 : ℝ) * Δ^[m+1] g x

private lemma shift_tail (g : ℝ → ℝ) (x : ℝ) (N : ℕ) :
    (∑ m ∈ range N, (-1 : ℝ)^m * Δ^[m] g (x+1)) =
      g x - (-1 : ℝ)^N * Δ^[N] g x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ, Function.iterate_succ_apply']
    change _ = _ - _ * (Δ^[N] g (x+1) - Δ^[N] g x)
    ring

private lemma logShift_power (N n : ℕ) (hn : n ≤ N) (x : ℝ) :
    logShift N (fun t => t^n) x = n * x^(n-1) := by
  induction n with
  | zero =>
    simp only [logShift, Nat.cast_zero, zero_mul]
    exact sum_eq_zero fun i _ => by
      rw [show Δ^[i+1] (fun t => t^0) = 0 from fwdDiff_iter_pow_eq_zero_of_lt (by omega)]
      simp
  | succ n ih =>
    have hz : Δ^[N] (fun t => t^n) = 0 := fwdDiff_iter_pow_eq_zero_of_lt (by omega)
    calc
      _ = x * logShift N (fun t => t^n) x +
          ∑ m ∈ range N, (-1 : ℝ)^m * Δ^[m] (fun t => t^n) (x+1) := by
        simp only [logShift, mul_sum, ← sum_add_distrib, pow_succ' _ n]
        refine sum_congr rfl fun m _ => ?_
        rw [product_diff]
        field_simp <;> ring
      _ = _ := by
        rw [ih (by omega), shift_tail, hz, Pi.zero_apply, Nat.cast_succ, Nat.add_sub_cancel]
        cases n <;> simp [pow_succ] <;> ring

private lemma logShift_B (n : ℕ) (x : ℝ) :
    logShift (n+1) (bernoulliFun (n+1)) x = (n+1 : ℝ)*bernoulliFun n x := by
  let c (k : ℕ) := (bernoulli (n+1-k) : ℝ) * (n+1).choose k
  have p : bernoulliFun (n+1) = ∑ k ∈ range (n+2), c k • (fun t : ℝ => t^k) := by
    ext t; simp [Finset.sum_apply, p593_l48, c]
  have d : HasDerivAt (bernoulliFun (n+1))
      (∑ k ∈ range (n+2), c k * ((k : ℝ)*x^(k-1))) x := by
    rw [p]
    exact HasDerivAt.sum fun k _ => (hasDerivAt_pow k x).const_mul (c k)
  have h := d.unique (hasDerivAt_bernoulliFun (n+1) x)
  rw [Nat.cast_succ, Nat.add_sub_cancel] at h
  rw [← h, p]
  simp only [logShift, Δ, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← logShift_power (n+1) k (mem_range_succ_iff.mp hk) x, logShift, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem p593_l52 (n : ℕ) (x : ℝ) :
    bernoulliFun n x = ∑ m ∈ range (n+1), 1 / (m+1 : ℝ) *
      ∑ k ∈ range (m+1), (-1 : ℝ)^k * m.choose k * (x+k)^n := by
  apply mul_left_cancel₀ (show (n+1 : ℝ) ≠ 0 by positivity)
  rw [← logShift_B, logShift, mul_sum]
  have b : Δ (bernoulliFun (n+1)) = (n+1 : ℝ) • (fun t : ℝ => t^n) := funext (differenceB n)
  refine sum_congr rfl fun m _ => ?_
  rw [Function.iterate_succ_apply, b, fwdDiff_iter_const_smul, Pi.smul_apply,
    smul_eq_mul, fwdDiff_iter_eq_sum_shift]
  simp only [mul_sum, zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  refine sum_congr rfl fun k hk => ?_
  have e : (-1 : ℝ)^m * (-1 : ℝ)^(m-k) = (-1 : ℝ)^k := by
    rw [← pow_add, show m+(m-k) = k+2*(m-k) by have := mem_range.mp hk; omega,
      pow_add, pow_mul]; norm_num
  rw [← e]; ring
abbrev AlternatingDifferenceExpansion := @p593_l52

theorem problem_d_2_2_a (x : ℝ) :
    bernoulliFun 0 x = 1 ∧ bernoulliFun 1 x = x-1/2 ∧
    bernoulliFun 2 x = x^2-x+1/6 ∧ bernoulliFun 3 x = x^3-3*x^2/2+x/2 := by
  refine ⟨bernoulliFun_zero _, bernoulliFun_one _, by simp [one_div], ?_⟩
  rw [p593_l48]; norm_num [sum_range_succ, Nat.choose, bernoulli]; ring
abbrev FirstFourBernoulliPolynomials := @problem_d_2_2_a

abbrev problem_d_2_2_a_origin := bernoulliFun_eval_zero
abbrev ConstantTermsAreBernoulli := @problem_d_2_2_a_origin

def generator (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => bernoulliFun n x / n.factorial

lemma generator_factor (x : ℝ) :
    generator x = bernoulliPowerSeries ℝ * PowerSeries.rescale x (PowerSeries.exp ℝ) := by
  have ne : PowerSeries.exp ℝ - 1 ≠ 0 := by
    intro h
    have e := congrArg (PowerSeries.coeff 1) h
    norm_num [PowerSeries.coeff_exp] at e
  apply mul_right_cancel₀ ne
  rw [mul_right_comm, bernoulliPowerSeries_mul_exp_sub_one]
  simpa [generator, bernoulliFun, Polynomial.eval_map_algebraMap, Algebra.smul_def,
    div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      Polynomial.bernoulli_generating_function x

-- Differentiate the factored series in the parameter, coefficient by
-- coefficient. The factor contributed by exp(xz) is the shift z.
theorem problem_d_2_2_b (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => PowerSeries.coeff (n+1) (generator y))
      (PowerSeries.coeff n (generator x)) x ∧
    HasDerivAt (bernoulliFun (n+1)) ((n+1 : ℝ)*bernoulliFun n x) x ∧
    bernoulliFun (n+1) x = (bernoulli (n+1) : ℝ) +
      (n+1 : ℝ)*(∫ t in (0 : ℝ)..x, bernoulliFun n t) := by
  let c := fun i => PowerSeries.coeff i (bernoulliPowerSeries ℝ)
  have e (m : ℕ) (y : ℝ) : PowerSeries.coeff m (generator y) =
      ∑ i ∈ range (m+1), c i * (y^(m-i) / ((m-i).factorial : ℝ)) := by
    rw [generator_factor, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [c, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  have h : HasDerivAt (fun y => PowerSeries.coeff (n+1) (generator y))
      (PowerSeries.coeff n (generator x)) x := by
    simp_rw [e]
    simp_rw [sum_range_succ _ (n+1), Nat.sub_self, pow_zero]
    apply HasDerivAt.add_const
    apply HasDerivAt.fun_sum
    intro i hi
    rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega]
    apply HasDerivAt.const_mul
    convert! (hasDerivAt_pow (n-i+1) x).div_const (((n-i+1).factorial : ℕ) : ℝ) using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
    field_simp
  refine ⟨h, ?_⟩
  simp only [generator, PowerSeries.coeff_mk] at h
  have hd : HasDerivAt (bernoulliFun (n+1)) ((n+1 : ℝ)*bernoulliFun n x) x := by
    convert! h.mul_const ((n+1).factorial : ℝ) using 1
    · funext t; field_simp
    · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; field_simp
  refine ⟨hd, ?_⟩
  simpa [integral_const_mul, bernoulliFun_eval_zero] using bernoulliFun_eq_integral n 0 x
abbrev DifferentiatePolynomialGenerator := @problem_d_2_2_b

end
end Zorich.MathematicalAnalysis1.AppendixD
