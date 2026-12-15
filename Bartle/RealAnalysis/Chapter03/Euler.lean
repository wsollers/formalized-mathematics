import Bartle.RealAnalysis.Chapter03.Numerics
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Finset Polynomial

def nodePoly (d : ℕ) : ℤ[X] := ∏ i ∈ range d, (X-C ((i:ℤ)+1))

theorem nodeNonzero (d : ℕ) : (nodePoly d).eval 0 ≠ 0 := by
  rw [nodePoly,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => by simp; omega

theorem nodeRoot {d i : ℕ} (hi : i ∈ range d) :
    (algebraMap ℤ ℂ ((i:ℤ)+1)) ∈ (nodePoly d).aroots ℂ := by
  refine mem_aroots.mpr ⟨fun h => nodeNonzero d (by simp [h]),?_⟩
  rw [aeval_algebraMap_apply_eq_algebraMap_eval,nodePoly,eval_prod]
  rw [prod_eq_zero hi (by simp),map_zero]

theorem largeApproximation (d B : ℕ) (A : ℝ) :
    ∃ (p : ℕ) (n : ℤ) (g : ℤ[X]) (δ : ℝ), B < p ∧ p.Prime ∧ ¬ (p:ℤ) ∣ n ∧ A*δ < 1 ∧
      ∀ i ∈ range d, |(n:ℝ)*Real.exp 1^(i+1)-(p:ℝ)*((g.eval ((i:ℤ)+1) : ℤ):ℝ)| ≤ δ := by
  obtain ⟨c,h⟩ := LindemannWeierstrass.exp_polynomial_approx _ (nodeNonzero d)
  have t : Lim (fun k => A*(c^k/(Nat.factorial (k-1):ℝ))) 0 := by
    apply (theorem_3_1_9 1).mp
    have u := (FloorSemiring.tendsto_pow_div_factorial_atTop c).const_mul (A*c)
    rw [mul_zero] at u
    apply u.congr'
    filter_upwards with k
    rw [definition_3_1_8,Nat.add_sub_cancel,pow_succ]; ring
  obtain ⟨N,k⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds one_pos))
  obtain ⟨p,r,hp⟩ := Nat.exists_infinite_primes (N+B+((nodePoly d).eval 0).natAbs+1)
  obtain ⟨n,hn,g,_,s⟩ := h p (by omega) hp
  refine ⟨p,n,g,_,by omega,hp,hn,k p (by omega),fun i hi => ?_⟩
  have e := s (nodeRoot hi)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval,zsmul_eq_mul,nsmul_eq_mul] at e
  have w : Complex.exp (algebraMap ℤ ℂ ((i:ℤ)+1)) = ((Real.exp 1^(i+1):ℝ):ℂ) := by
    rw [Complex.ofReal_pow,Complex.ofReal_exp,Complex.ofReal_one,← Complex.exp_nat_mul]
    simp
  rw [w] at e
  have m : ‖(((n:ℝ)*Real.exp 1^(i+1)-(p:ℝ)*((g.eval ((i:ℤ)+1) : ℤ):ℝ):ℝ):ℂ)‖ ≤
      c^p/(Nat.factorial (p-1):ℝ) := by simpa using e
  rwa [Complex.norm_real,Real.norm_eq_abs] at m

-- 85:7-8 EulerTranscendental
theorem p085_l07 : Transcendental ℤ (Real.exp 1) := by
  intro alg
  obtain ⟨q,hq,e⟩ := alg.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (Real.exp_pos 1).ne')
  let a := fun i => q.coeff (i+1)
  let D := range q.natDegree
  let A : ℝ := ∑ i ∈ D, |(a i:ℝ)|
  obtain ⟨p,n,g,δ,b,hp,hn,k,w⟩ := largeApproximation q.natDegree (q.coeff 0).natAbs A
  let T := ∑ i ∈ D, a i*g.eval ((i:ℤ)+1)
  let z := n*q.coeff 0 + (p:ℤ)*T
  have u : z ≠ 0 := by
    intro hz
    have v : (p:ℤ) ∣ n*q.coeff 0 := ⟨-T,by unfold z at hz; linarith⟩
    have l := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd v).resolve_left hn
    exact b.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (Int.natCast_dvd.mp l))
  let R := fun i : ℕ => (n:ℝ)*Real.exp 1^(i+1)-(p:ℝ)*((g.eval ((i:ℤ)+1) : ℤ):ℝ)
  have v : (∑ i ∈ D, (a i:ℝ)*Real.exp 1^(i+1)) = -(q.coeff 0:ℝ) := by
    rw [aeval_eq_sum_range,sum_range_succ'] at e
    simp only [zsmul_eq_mul,pow_zero,mul_one] at e
    exact eq_neg_of_add_eq_zero_left e
  have j : (∑ i ∈ D, (a i:ℝ)*R i) = -(z:ℝ) := by
    calc
      _ = ∑ i ∈ D, ((n:ℝ)*((a i:ℝ)*Real.exp 1^(i+1))-(p:ℝ)*((a i:ℝ)*((g.eval ((i:ℤ)+1) : ℤ):ℝ))) :=
        sum_congr rfl fun i _ => by unfold R; ring
      _ = _ := by
        rw [sum_sub_distrib,← mul_sum,← mul_sum,v]
        simp only [z,T,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum]; ring
  have t : |(z:ℝ)| < 1 := by
    rw [← abs_neg,← j]
    refine (abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ k)
    unfold A; rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (w i hi) (abs_nonneg _)
  have : |z| < (1:ℤ) := by exact_mod_cast t
  exact u (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg z)))

abbrev EulerTranscendental := @p085_l07

end
end Bartle.RealAnalysis.Chapter03
