import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.EulerNumber
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Order.Floor

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Polynomial

theorem helper_integer_root_polynomial (d : ℕ) :
    let f : ℤ[X] := ∏ i ∈ Finset.range d, (X-C ((i+1:ℕ):ℤ))
    f.eval 0 ≠ 0 ∧ ∀ i ∈ Finset.range d, ((i+1:ℕ):ℂ) ∈ f.aroots ℂ := by
  dsimp only
  have hf : (∏ i ∈ Finset.range d, (X-C ((i+1:ℕ):ℤ))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simp only [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero]
    exact_mod_cast Nat.ne_of_gt (Nat.succ_pos i)
  refine ⟨hf,fun i hi => Polynomial.mem_aroots.mpr ⟨?_,?_⟩⟩
  · intro h
    apply hf
    simpa only [eval_zero] using congrArg (Polynomial.eval 0) h
  · rw [map_prod]
    apply Finset.prod_eq_zero hi
    simp
abbrev AuxiliaryPolynomialHasPositiveIntegerRoots := @helper_integer_root_polynomial

theorem helper_factorial_approximation_decay (c A : ℝ) :
    Tendsto (fun p : ℕ => A*c^p/((p-1).factorial:ℝ)) atTop (𝓝 0) := by
  have ht := ((FloorSemiring.tendsto_pow_div_factorial_atTop c).const_mul c).const_mul A
  have hs : Tendsto (fun p : ℕ => p-1) atTop atTop := tendsto_sub_atTop_nat 1
  have hh := ht.comp hs
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with p hp
  dsimp only [Function.comp_def]
  have he : c^p = c*c^(p-1) := by
    nth_rw 1 [← Nat.sub_add_cancel hp]
    rw [pow_succ']
  rw [he]
  ring
abbrev FactorialApproximationErrorsVanish := @helper_factorial_approximation_decay

theorem helper_exponential_integer_relation (a : ℕ → ℤ) (d : ℕ) (ha : a 0 ≠ 0) :
    (a 0:ℂ) + ∑ i ∈ Finset.range d, (a (i+1):ℂ)*Complex.exp ((i+1:ℕ):ℂ) ≠ 0 := by
  intro hrel
  let f : ℤ[X] := ∏ i ∈ Finset.range d, (X-C ((i+1:ℕ):ℤ))
  obtain ⟨hf,hroots⟩ := helper_integer_root_polynomial d
  obtain ⟨c,hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  let A : ℝ := ∑ i ∈ Finset.range d, ‖(a (i+1):ℂ)‖
  have hlim := helper_factorial_approximation_decay c A
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N (max (f.eval 0).natAbs (a 0).natAbs)+1)
  have hpN : N ≤ p := by omega
  have hpf : (f.eval 0).natAbs < p := by omega
  have hpa : (a 0).natAbs < p := by omega
  obtain ⟨b,hb,g,hgdeg,hg⟩ := hc p hpf hprime
  let z : ℤ := a 0*b + p*∑ i ∈ Finset.range d, a (i+1)*g.eval ((i+1:ℕ):ℤ)
  have hz : z ≠ 0 := by
    intro hz0
    have hd : (p:ℤ) ∣ a 0*b := by
      have hsum : (p:ℤ) ∣ (p:ℤ)*∑ i ∈ Finset.range d, a (i+1)*g.eval ((i+1:ℕ):ℤ) := dvd_mul_right _ _
      have hzero : (p:ℤ) ∣ z := hz0 ▸ dvd_zero _
      exact (dvd_add_left hsum).mp hzero
    rcases Int.Prime.dvd_mul hprime hd with h | h
    · exact (not_le_of_gt hpa) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h)
    · exact hb (Int.natCast_dvd.mpr h)
  have heval (i : ℕ) : (aeval ((i+1:ℕ):ℂ)) g = ((g.eval ((i+1:ℕ):ℤ):ℤ):ℂ) := by
    simpa only [Int.cast_natCast,eq_intCast] using
      (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) ((i+1:ℕ):ℤ) g)
  have hid : (∑ i ∈ Finset.range d, (a (i+1):ℂ)*
      ((b:ℂ)*Complex.exp ((i+1:ℕ):ℂ) - (p:ℂ)*((g.eval ((i+1:ℕ):ℤ):ℤ):ℂ))) = -(z:ℂ) := by
    simp only [z,Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_natCast]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ Finset.range d, (a (i+1):ℂ)*((b:ℂ)*Complex.exp ((i+1:ℕ):ℂ))) =
        (b:ℂ)*∑ i ∈ Finset.range d, (a (i+1):ℂ)*Complex.exp ((i+1:ℕ):ℂ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
    have h2 : (∑ i ∈ Finset.range d, (a (i+1):ℂ)*((p:ℂ)*((g.eval ((i+1:ℕ):ℤ):ℤ):ℂ))) =
        (p:ℂ)*∑ i ∈ Finset.range d, (a (i+1):ℂ)*((g.eval ((i+1:ℕ):ℤ):ℤ):ℂ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
    rw [h1,h2]
    have hr : ∑ i ∈ Finset.range d, (a (i+1):ℂ)*Complex.exp ((i+1:ℕ):ℂ) = -(a 0:ℂ) :=
      eq_neg_of_add_eq_zero_right hrel
    rw [hr]
    ring
  have hbound : ‖(z:ℂ)‖ ≤ A*c^p/((p-1).factorial:ℝ) := by
    rw [← norm_neg,← hid]
    calc
      _ ≤ ∑ i ∈ Finset.range d, ‖(a (i+1):ℂ)*
          ((b:ℂ)*Complex.exp ((i+1:ℕ):ℂ) - (p:ℂ)*((g.eval ((i+1:ℕ):ℤ):ℤ):ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, ‖(a (i+1):ℂ)‖*(c^p/((p-1).factorial:ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hh := hg (hroots i hi)
        simpa only [zsmul_eq_mul,nsmul_eq_mul,heval] using hh
      _ = _ := by rw [← Finset.sum_mul]; dsimp only [A]; ring
  have hone : (1:ℝ) ≤ ‖(z:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  exact (not_lt_of_ge hone) (hbound.trans_lt (hN p hpN))
abbrev IntegerExponentialLinearRelationsAreNonzero := @helper_exponential_integer_relation

theorem e_transcendental : Transcendental ℚ definition_3_30 := by
  intro h
  have hZ : IsAlgebraic ℤ definition_3_30 := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h
  have he : definition_3_30 ∈ nonZeroDivisors ℝ := by
    rw [mem_nonZeroDivisors_iff_ne_zero,definition_3_30_eq_exp]
    exact Real.exp_ne_zero 1
  obtain ⟨p,hp0,hp⟩ := hZ.exists_nonzero_coeff_and_aeval_eq_zero he
  apply helper_exponential_integer_relation p.coeff p.natDegree hp0
  have hr : (∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i:ℝ)*(Real.exp 1)^i) = 0 := by
    simpa only [aeval_eq_sum_range,eq_intCast,definition_3_30_eq_exp,zsmul_eq_mul] using hp
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  rw [Finset.sum_range_succ'] at hc
  simp only [pow_zero,mul_one] at hc
  rw [add_comm] at hc
  simpa only [← Complex.exp_nat_mul,mul_one] using hc
abbrev EulerNumberIsTranscendental := @e_transcendental

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
