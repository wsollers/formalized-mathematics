import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! The two asides on p. 95 need more than irrationality. Use the analytic
approximation for an integer polynomial vanishing at all nonzero exponents.
Only the real part of the weighted polynomial sum needs a denominator bound. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Filter Polynomial

private theorem simultaneousRoots {ι : Type} (s : Finset ι) (r : ι → ℂ)
    (h : ∀ i ∈ s, r i ≠ 0 ∧ IsAlgebraic ℤ (r i)) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ ∀ i ∈ s, r i ∈ f.aroots ℂ := by
  classical
  choose! g c z using fun i (hi : i ∈ s) =>
    (h i hi).2.exists_nonzero_coeff_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero (h i hi).1)
  let f := ∏ i ∈ s, g i
  have v : f.eval 0 ≠ 0 := by
    unfold f
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [← coeff_zero_eq_eval_zero]
      exact c i hi
  refine ⟨f,v,fun i hi => mem_aroots.mpr ⟨fun e => v (by rw [e,eval_zero]),?_⟩⟩
  unfold f
  rw [map_prod]
  exact Finset.prod_eq_zero hi (z i hi)

theorem noExponentialRelation {ι : Type} (s : Finset ι) (r : ι → ℂ) (w : ι → ℤ)
    (a d : ℤ) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ i ∈ s, r i ≠ 0 ∧ IsAlgebraic ℤ (r i))
    (hclear : ∀ (g : ℤ[X]) (L : ℕ), g.natDegree ≤ L → ∃ k : ℤ,
      (d:ℝ)^L * (∑ i ∈ s, (w i:ℂ) * aeval (r i) g).re = (k:ℝ)) :
    (a:ℂ) + ∑ i ∈ s, (w i:ℂ) * Complex.exp (r i) ≠ 0 := by
  intro relation
  obtain ⟨f,hf,roots⟩ := simultaneousRoots s r h
  obtain ⟨c,approx⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  let B := ∑ i ∈ s, ‖(w i:ℂ)‖
  have decay := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop
    B (c * |(d:ℝ)|^f.natDegree) 1
  obtain ⟨N,H⟩ := eventually_atTop.1 (decay.eventually_lt_const zero_lt_one)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes
    (N + (f.eval 0).natAbs + a.natAbs + d.natAbs + 1)
  obtain ⟨n,hn,g,hg,err⟩ := approx p (by omega) prime
  let L := p * f.natDegree
  obtain ⟨k,hk⟩ := hclear g L (hg.trans (Nat.sub_le _ _))
  let E := ∑ i ∈ s, (w i:ℂ) * (n • Complex.exp (r i) - p • aeval (r i) g)
  have small : |(d:ℝ)^L * E.re| < 1 := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |(d:ℝ)|^L * ‖E‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm E) (by positivity)
      _ ≤ |(d:ℝ)|^L * (B * (c^p / (Nat.factorial (p-1):ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold B E
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (err (roots i hi)) (norm_nonneg _)
      _ = B * (c * |(d:ℝ)|^f.natDegree)^p / (Nat.factorial (p-1):ℝ) := by
        rw [show L = f.natDegree*p from Nat.mul_comm _ _,pow_mul,mul_pow]
        ring
      _ < 1 := H p (by omega)
  have eq : E = (n:ℂ) * (-(a:ℂ)) - (p:ℂ) * (∑ i ∈ s, (w i:ℂ) * aeval (r i) g) := by
    rw [← eq_neg_of_add_eq_zero_right relation,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul,nsmul_eq_mul]
    ring
  have Z : (d:ℝ)^L * E.re = ((-(d^L*n*a) - (p:ℤ)*k : ℤ):ℝ) := by
    rw [eq]
    simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
      Complex.intCast_re,Complex.intCast_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    rw [← hk]
    ring
  rw [Z] at small
  have u : |-(d^L*n*a) - (p:ℤ)*k| < (1:ℤ) := by exact_mod_cast small
  obtain ⟨l,t⟩ := abs_lt.mp u
  have div : (p:ℤ) ∣ d^L*n*a := ⟨-k,by rw [mul_neg]; omega⟩
  have P := Nat.prime_iff_prime_int.mp prime
  have nodiv (z : ℤ) (nz : z ≠ 0) (b : z.natAbs < p) : ¬ (p:ℤ) ∣ z :=
    fun v => b.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp v))
  rcases P.dvd_mul.mp div with v|v
  · rcases P.dvd_mul.mp v with u|u
    · exact nodiv d hd (by omega) (P.dvd_of_dvd_pow u)
    · exact hn u
  · exact nodiv a ha (by omega) v

private theorem gaussianEval (m : ℕ) (g : ℤ[X]) :
    ∃ a b : ℤ, (aeval ((m:ℂ)*Complex.I) g).re = a ∧
      (aeval ((m:ℂ)*Complex.I) g).im = b := by
  induction g using Polynomial.induction_on with
  | C c => exact ⟨c,0,by simp,by simp⟩
  | add f g hf hg =>
    obtain ⟨a,b,u,v⟩ := hf
    obtain ⟨c,d,p,q⟩ := hg
    exact ⟨a+c,b+d,by simp [u,p],by simp [v,q]⟩
  | monomial n c ih =>
    obtain ⟨a,b,u,v⟩ := ih
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    refine ⟨-b*m,a*m,?_,?_⟩ <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
        Complex.I_re,Complex.I_im,u,v,Int.cast_mul,Int.cast_neg,Int.cast_natCast] <;> ring

private theorem expITranscendental : Transcendental ℤ (Complex.exp Complex.I) := by
  intro h
  obtain ⟨f,hf,rel⟩ := h.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (Complex.exp_ne_zero _))
  let r (i : ℕ) := ((i+1:ℕ):ℂ)*Complex.I
  let w (i : ℕ) := f.coeff (i+1)
  apply noExponentialRelation (Finset.range f.natDegree) r w (f.coeff 0) 1 hf one_ne_zero
  · intro i _
    exact ⟨mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i) Complex.I_ne_zero,
      (isAlgebraic_nat (i+1)).mul Complex.isIntegral_int_I.isAlgebraic⟩
  · intro g L _
    choose a b u v using fun i : ℕ => gaussianEval (i+1) g
    refine ⟨∑ i ∈ Finset.range f.natDegree, w i * a i,?_⟩
    simp only [r,Int.cast_one,one_pow,one_mul,Complex.re_sum,Complex.mul_re,
      Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,u,Int.cast_sum,Int.cast_mul]
  · rw [aeval_eq_sum_range,Finset.sum_range_succ',add_comm] at rel
    simpa only [r,w,Complex.exp_nat_mul,zsmul_eq_mul,pow_zero,mul_one] using rel

-- 112:12-16 The cosine of one radian is transcendental: algebraicity would carry over to exp(i).
theorem p112_l12_cos : Transcendental ℚ (Real.cos 1) := by
  intro h
  have c : IsAlgebraic ℤ (Complex.cos 1) := by
    have u : IsAlgebraic ℚ (algebraMap ℝ ℂ (Real.cos 1)) := h.algebraMap
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
    change IsAlgebraic ℚ ((Real.cos 1:ℝ):ℂ) at u
    simpa only [Complex.ofReal_cos,Complex.ofReal_one] using u
  have s : IsAlgebraic ℤ (Complex.sin 1) := by
    apply IsAlgebraic.of_pow (show 0<2 by decide)
    rw [Complex.sin_sq]
    exact isAlgebraic_one.sub (c.pow 2)
  apply expITranscendental
  simpa only [← Complex.exp_mul_I,one_mul] using c.add (s.mul Complex.isIntegral_int_I.isAlgebraic)

abbrev TranscendentalCosineOne := p112_l12_cos

end Tao.Analysis1.Chapter05
