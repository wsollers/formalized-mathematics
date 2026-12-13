import Bruckner.ElementaryRealAnalysis.Chapter02.CountableCardinality
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-! # §2.3 · Euler's number is transcendental (PDF 63, printed page 41)

Hermite's argument needs only the analytic estimate at the positive exponents
of a putative relation. At these points the auxiliary polynomial takes integer
values, so the weighted approximation error has a nonzero residue modulo `p`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Polynomial

private theorem hermite_relation (q : ℤ[X]) (h₀ : q.coeff 0 ≠ 0)
    (hq : aeval (Real.exp 1) q = 0) :
    (∑ i ∈ q.support.erase 0, (q.coeff i : ℂ) * Complex.exp (i : ℂ)) = -(q.coeff 0 : ℂ) := by
  have hexp (i : ℕ) : Real.exp 1 ^ i = Real.exp (i : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def,
    ← Finset.sum_erase_add _ _ (Polynomial.mem_support_iff.mpr h₀), pow_zero, mul_one] at hq
  simpa only [eq_intCast (algebraMap ℤ ℝ), hexp, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_exp, Complex.ofReal_natCast, Complex.ofReal_neg]
    using congrArg Complex.ofReal (eq_neg_of_add_eq_zero_left hq)

-- Choose a single prime and a common error bound for every exponent in the support.
private theorem hermite_approximants (s : Finset ℕ) (hs : 0 ∉ s) (a : ℕ → ℤ) :
    ∃ (p : ℕ) (n : ℤ) (g : ℤ[X]) (δ : ℝ),
      p.Prime ∧ (a 0).natAbs < p ∧ ¬ (p : ℤ) ∣ n ∧
      (∑ i ∈ s, ‖(a i : ℂ)‖) * δ < 1 ∧
      ∀ i ∈ s, ‖(n : ℂ) * Complex.exp (i : ℂ) - (p : ℂ) * ((g.eval (i : ℤ) : ℤ) : ℂ)‖ ≤ δ := by
  let f : ℤ[X] := ∏ i ∈ s, (X - C (i : ℤ))
  have hf : f.eval 0 ≠ 0 := by
    dsimp only [f]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hi₀ : i ≠ 0 := fun h => hs (h ▸ hi)
    rw [eval_sub, eval_X, eval_C, zero_sub]
    exact neg_ne_zero.mpr (by exact_mod_cast hi₀)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  let A := ∑ i ∈ s, ‖(a i : ℂ)‖
  have htail := (FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop A c 1).eventually_lt_const
    (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
  obtain ⟨p, hp, hprime⟩ :=
    Nat.exists_infinite_primes (max N (max (f.eval 0).natAbs (a 0).natAbs + 1))
  obtain ⟨hNp, hlt⟩ := max_le_iff.mp hp
  obtain ⟨hfp, hap⟩ := max_lt_iff.mp (Nat.lt_of_succ_le hlt)
  obtain ⟨n, hn, g, -, hg⟩ := hc p hfp hprime
  refine ⟨p, n, g, c ^ p / ((p - 1).factorial : ℝ), hprime, hap, hn, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact hN p hNp
  intro i hi
  have hroot : (i : ℂ) ∈ f.aroots ℂ := by
    refine Polynomial.mem_aroots.mpr ⟨?_, ?_⟩
    · intro h
      apply hf
      rw [h, eval_zero]
    dsimp only [f]
    rw [map_prod]
    refine Finset.prod_eq_zero hi ?_
    rw [map_sub, aeval_X, aeval_C, eq_intCast (algebraMap ℤ ℂ), Int.cast_natCast, sub_self]
  have heval : aeval (i : ℂ) g = ((g.eval (i : ℤ) : ℤ) : ℂ) := by
    simpa only [eq_intCast (algebraMap ℤ ℂ), Int.cast_natCast] using
      (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (i : ℤ) g)
  simpa only [zsmul_eq_mul, nsmul_eq_mul, heval] using hg hroot

private theorem hermite_integer_bound (a n b : ℤ) {p : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hap : a.natAbs < p) (hn : ¬ (p : ℤ) ∣ n) :
    1 ≤ ‖((a * n + (p : ℤ) * b : ℤ) : ℂ)‖ := by
  have hz : a * n + (p : ℤ) * b ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ a * n := by
      rw [← dvd_add_left (dvd_mul_right (p : ℤ) b), h]
      exact dvd_zero _
    have hda := (Int.Prime.dvd_mul' hp hd).resolve_right hn
    exact (not_le_of_gt hap) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp hda))
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

private theorem hermite_no_relation (s : Finset ℕ) (hs : 0 ∉ s) (a : ℕ → ℤ) (ha : a 0 ≠ 0)
    (hrel : (∑ i ∈ s, (a i : ℂ) * Complex.exp (i : ℂ)) = -(a 0 : ℂ)) : False := by
  obtain ⟨p, n, g, δ, hp, hap, hn, hδ, hg⟩ := hermite_approximants s hs a
  let err (i : ℕ) := (n : ℂ) * Complex.exp (i : ℂ) - (p : ℂ) * ((g.eval (i : ℤ) : ℤ) : ℂ)
  let b := ∑ i ∈ s, a i * g.eval (i : ℤ)
  have hsum : (∑ i ∈ s, (a i : ℂ) * err i) = -((a 0 * n + (p : ℤ) * b : ℤ) : ℂ) := by
    calc
      _ = (n : ℂ) * (∑ i ∈ s, (a i : ℂ) * Complex.exp (i : ℂ)) -
          (p : ℂ) * (∑ i ∈ s, (a i : ℂ) * ((g.eval (i : ℤ) : ℤ) : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [err]
        ring
      _ = _ := by
        rw [hrel]
        simp only [b, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
        ring
  have hsmall : ‖∑ i ∈ s, (a i : ℂ) * err i‖ < 1 := by
    calc
      _ ≤ ∑ i ∈ s, ‖(a i : ℂ) * err i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ‖(a i : ℂ)‖ * δ := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hg i hi) (norm_nonneg _)
      _ < 1 := by rwa [← Finset.sum_mul]
  rw [hsum, norm_neg] at hsmall
  exact (not_lt_of_ge (hermite_integer_bound (a 0) n b hp ha hap hn)) hsmall

/-- Exercise 2.3.10, the example in line 20: `e` satisfies no nonzero integer polynomial. -/
theorem p063_l20 : TranscendentalReal (Real.exp 1) := by
  intro h
  obtain ⟨q, h₀, hq⟩ := h.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (Real.exp_ne_zero 1))
  exact hermite_no_relation (q.support.erase 0) (Finset.notMem_erase _ _) q.coeff h₀
    (hermite_relation q h₀ hq)

abbrev EulerNumberTranscendental := p063_l20

/-- Clearing denominators gives the usual formulation over the rationals. -/
theorem p063_l20_rat : Transcendental ℚ (Real.exp 1) := by
  intro h
  exact p063_l20 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)

abbrev EulerNumberTranscendentalOverRationals := p063_l20_rat

end Bruckner.ElementaryRealAnalysis.Chapter02
