import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Ring

/-! §13.15.15, PDF 950:5. The one-radian multiplier really is transcendental.
Only the analytic approximation in Lindemann's argument is needed: at integral
multiples of `I` the auxiliary polynomial takes Gaussian integer values. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Polynomial
open scoped Nat

private theorem integralCoordinatesAtImaginaryMultiple (j : ℕ) (g : ℤ[X]) :
    ∃ a b : ℤ, (aeval ((j : ℂ) * Complex.I) g).re = a ∧
      (aeval ((j : ℂ) * Complex.I) g).im = b := by
  induction g using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast (algebraMap ℤ ℂ)]
    exact ⟨a, 0, Complex.intCast_re _, by rw [Complex.intCast_im, Int.cast_zero]⟩
  | add g h hg hh =>
    obtain ⟨a, b, ha, hb⟩ := hg
    obtain ⟨c, d, hc, hd⟩ := hh
    refine ⟨a + c, b + d, ?_, ?_⟩ <;>
      simp only [map_add, Complex.add_re, Complex.add_im, ha, hb, hc, hd, Int.cast_add]
  | monomial k a ih =>
    obtain ⟨b, c, hb, hc⟩ := ih
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    refine ⟨-(c * j), b * j, ?_, ?_⟩ <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.I_re, Complex.I_im, hb, hc, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
        zero_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero]

private theorem polynomialForImaginaryMultiples (s : Finset ℕ) (hs : 0 ∉ s) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ ∀ j ∈ s, (j : ℂ) * Complex.I ∈ f.aroots ℂ := by
  let f : ℤ[X] := ∏ j ∈ s, (X ^ 2 + (j : ℤ[X]) ^ 2)
  have hf : f.eval 0 ≠ 0 := by
    unfold f
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hj0 : j ≠ 0 := by rintro rfl; exact hs hj
    simpa only [eval_add, eval_pow, eval_X, eval_natCast, zero_pow (by decide : 2 ≠ 0),
      zero_add] using pow_ne_zero 2 (Nat.cast_ne_zero.mpr hj0 : (j : ℤ) ≠ 0)
  refine ⟨f, hf, fun j hj => mem_aroots.mpr ⟨?_, ?_⟩⟩
  · intro h
    exact hf (by rw [h, eval_zero])
  · unfold f
    rw [map_prod]
    apply Finset.prod_eq_zero hj
    rw [map_add, map_pow, aeval_X, map_pow, map_natCast, mul_pow, Complex.I_sq,
      mul_neg_one, neg_add_cancel]

private theorem largePrimeForApproximation (A c : ℝ) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ A * (c ^ p / (p - 1)!) < 1 := by
  have h := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop A c 1
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (h.eventually_lt_const zero_lt_one)
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (N + 1) m)
  obtain ⟨hN, hm'⟩ := max_le_iff.mp hle
  exact ⟨p, hN, hp, by rw [← mul_div_assoc]; exact hm p hm'⟩

-- A linear relation would turn the weighted approximation errors into an integer.
private theorem integerErrorBound (s : Finset ℕ) (a b : ℕ → ℤ) (x : ℕ → ℝ)
    (n : ℤ) (p : ℕ) (δ : ℝ)
    (hrel : (a 0 : ℝ) + ∑ j ∈ s, (a j : ℝ) * x j = 0)
    (herr : ∀ j ∈ s, |(n : ℝ) * x j - p * (b j : ℝ)| ≤ δ) :
    |((n * a 0 + p * ∑ j ∈ s, a j * b j : ℤ) : ℝ)| ≤ (∑ j ∈ s, |(a j : ℝ)|) * δ := by
  have hid : ((n * a 0 + p * ∑ j ∈ s, a j * b j : ℤ) : ℝ) =
      ∑ j ∈ s, ((p : ℝ) * ((a j : ℝ) * b j) - (n : ℝ) * ((a j : ℝ) * x j)) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      eq_neg_of_add_eq_zero_left hrel]
    ring
  rw [hid, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [mul_left_comm (p : ℝ), mul_left_comm (n : ℝ), ← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (herr j hj) (abs_nonneg _)

theorem exercise_13_15_15_transcendental : Transcendental ℤ (Complex.exp Complex.I) := by
  intro h
  obtain ⟨q, hq0, hq⟩ := h.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (Complex.exp_ne_zero _))
  let s := (Finset.range (q.natDegree + 1)).erase 0
  let x : ℕ → ℝ := fun j => (Complex.exp ((j : ℂ) * Complex.I)).re
  have hrel : (q.coeff 0 : ℝ) + ∑ j ∈ s, (q.coeff j : ℝ) * x j = 0 := by
    have hmem : 0 ∈ Finset.range (q.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    rw [aeval_eq_sum_range, ← Finset.add_sum_erase _ _ hmem] at hq
    simpa only [s, x, Complex.exp_nat_mul, pow_zero, zsmul_eq_mul, mul_one,
      Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re hq
  obtain ⟨f, hf, hroots⟩ := polynomialForImaginaryMultiples s (Finset.notMem_erase _ _)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  obtain ⟨p, hlarge, hp, hsmall⟩ := largePrimeForApproximation
    (∑ j ∈ s, |(q.coeff j : ℝ)|) c (max (f.eval 0).natAbs (q.coeff 0).natAbs)
  obtain ⟨hpf, hpq⟩ := max_lt_iff.mp hlarge
  obtain ⟨n, hn, g, _, hg⟩ := hc p hpf hp
  have hint (j : ℕ) : ∃ a : ℤ, (aeval ((j : ℂ) * Complex.I) g).re = a := by
    obtain ⟨a, _, ha, _⟩ := integralCoordinatesAtImaginaryMultiple j g
    exact ⟨a, ha⟩
  choose b hb using hint
  have herr (j : ℕ) (hj : j ∈ s) :
      |(n : ℝ) * x j - p * (b j : ℝ)| ≤ c ^ p / (p - 1)! := by
    have he := (Complex.abs_re_le_norm _).trans (hg (hroots j hj))
    simpa only [x, zsmul_eq_mul, nsmul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, hb] using he
  let m : ℤ := n * q.coeff 0 + p * ∑ j ∈ s, q.coeff j * b j
  have hm : m ≠ 0 := by
    intro hm0
    have hd : (p : ℤ) ∣ n * q.coeff 0 := by
      rw [← dvd_add_left (dvd_mul_right (p : ℤ) (∑ j ∈ s, q.coeff j * b j))]
      change (p : ℤ) ∣ m
      rw [hm0]
      exact dvd_zero _
    exact hpq.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hq0)
      (Int.natCast_dvd.mp ((Int.Prime.dvd_mul' hp hd).resolve_left hn)))
  have hle : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  exact hle.not_gt ((integerErrorBound s q.coeff b x n p _ hrel herr).trans_lt hsmall)

abbrev OneRadianMultiplierIsTranscendental := exercise_13_15_15_transcendental

end Bruckner.ElementaryRealAnalysis.Chapter13
