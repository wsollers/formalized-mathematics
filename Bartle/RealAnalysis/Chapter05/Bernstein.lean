import Bartle.RealAnalysis.Chapter05.Interpolation
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Bernstein

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Polynomial
open scoped unitInterval
variable {f : ℝ → ℝ} {a b ε : ℝ} {n : ℕ}

theorem p155_l17 (n : ℕ) : ∃ f : ℝ → ℝ, Continuous f ∧
    ∀ P : ℝ[X], p152_l53 (Icc 0 n) f (fun x => P.eval x) 1 → n ≤ P.natDegree := by
  classical
  refine ⟨fun x => Real.cos (x*Real.pi),by fun_prop,fun P h => ?_⟩
  have E (k : ℕ) (hk : k ≤ n) : |(-1:ℝ)^k-P.eval (k:ℝ)| < 1 := by
    simpa [Real.cos_nat_mul_pi] using h (k:ℝ) ⟨Nat.cast_nonneg _,by exact_mod_cast hk⟩
  have z : P ≠ 0 := by intro t; have w := E 0 (Nat.zero_le _); norm_num [t] at w
  have H (k : ℕ) (hk : k < n) : ∃ x ∈ Ioo (k:ℝ) (k+1), P.eval x = 0 := by
    have u := abs_lt.mp (E k hk.le)
    have v := abs_lt.mp (E (k+1) hk)
    rw [pow_succ,Nat.cast_add,Nat.cast_one] at v
    apply theorem_5_3_5 (a := k) (b := k+1) (by linarith) P.continuous.continuousOn
    rcases Nat.even_or_odd k with e|e
    · rw [e.neg_one_pow] at u v
      exact Or.inr ⟨by linarith,by linarith⟩
    rw [e.neg_one_pow] at u v
    exact Or.inl ⟨by linarith,by linarith⟩
  choose! x X Z using H
  have lt (i j : ℕ) (hi : i < n) (hj : j < n) (l : i < j) : x i < x j :=
    ((X i hi).2.trans_le (show (i:ℝ)+1 ≤ j by exact_mod_cast Nat.succ_le_of_lt l)).trans (X j hj).1
  have t : InjOn x ↑(Finset.range n) := by
    intro i hi j hj e
    have hi_lt :=  Finset.mem_range.mp hi
    have hj_lt :=  Finset.mem_range.mp hj
    rcases lt_trichotomy i j with q|q|q
    · exact ((lt i j hi_lt hj_lt q).ne e).elim
    · exact q
    exact ((lt j i hj_lt hi_lt q).ne e.symm).elim
  have b : ((Finset.range n).image x).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (show y ∈ (Finset.range n).image x from hy)
    exact (mem_roots z).mpr (Z k (Finset.mem_range.mp hk))
  simpa [Finset.card_image_of_injOn t] using b

theorem theorem_5_4_14 (p : ContinuousOn f (Icc a b)) (h : 0 < ε) :
    ∃ P : ℝ[X], p152_l53 (Icc a b) f (fun x => P.eval x) ε := by
  obtain ⟨P,H⟩ := exists_polynomial_near_of_continuousOn a b f p ε h
  exact ⟨P,fun x hx => by rw [abs_sub_comm]; exact H x hx⟩

def p155_l29 (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n+1), C (f (k/(n:ℝ))) * bernsteinPolynomial ℝ n k
abbrev B := p155_l29
theorem p155_l31 (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (B f n).eval x = ∑ k ∈ Finset.range (n+1),
      f (k/(n:ℝ)) * ((n.choose k : ℝ) * x^k * (1-x)^(n-k)) := by
  simp [B,p155_l29,bernsteinPolynomial,eval_finsetSum]
theorem p155_l34 (f : ℝ → ℝ) (n : ℕ) : (B f n).natDegree ≤ n := by
  unfold B p155_l29
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  have l : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  unfold bernsteinPolynomial
  have t : natDegree (1-X : ℝ[X]) ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  grw [natDegree_mul_le, natDegree_mul_le, natDegree_mul_le, natDegree_pow_le_of_le (n-k) t]
  simp [Nat.add_sub_of_le l]
theorem p155_l38_counterexample :
    (Nat.choose 4 1 : ℝ) ≠ (Nat.factorial 4:ℝ)/(Nat.factorial 1 * ((4:ℝ)-1)) := by
  norm_num [Nat.factorial]
theorem p155_l38_corrected {k : ℕ} (h : k ≤ n) :
    n.choose k = n.factorial / (k.factorial * (n-k).factorial) ∧
    n.choose k = n.descFactorial k / k.factorial :=
  ⟨Nat.choose_eq_factorial_div_factorial h,Nat.choose_eq_descFactorial_div_factorial _ _⟩

abbrev onUnit (p : ContinuousOn f (Icc 0 1)) : C(I,ℝ) :=
  ⟨fun t => f t,continuousOn_iff_continuous_restrict.mp p⟩
theorem sampleBridge (p : ContinuousOn f (Icc 0 1)) (n : ℕ) (x : I) :
    (B f n).eval (x:ℝ) = bernsteinApproximation n (onUnit p) x := by
  rw [p155_l31,Finset.sum_range,bernsteinApproximation.apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [bernstein_apply,smul_eq_mul,mul_comm] <;> rfl
theorem theorem_5_4_15 (p : ContinuousOn f (Icc 0 1)) (he : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, p152_l53 (Icc 0 1) f (fun x => (B f n).eval x) ε := by
  obtain ⟨N,H⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (bernsteinApproximation_uniform (onUnit p)) ε he)
  refine ⟨max N 1,le_max_right _ _,fun n hn x hx => ?_⟩
  let t : I := ⟨x,hx⟩
  have q := (ContinuousMap.dist_apply_le_dist t).trans_lt (H n (by omega))
  rw [Real.dist_eq,← sampleBridge,abs_sub_comm] at q
  exact q
theorem p156_l09 (l : a < b) (p : ContinuousOn f (Icc a b)) (he : 0 < ε) :
    let F := fun t => f (a+(b-a)*t)
    ContinuousOn F (Icc 0 1) ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      p152_l53 (Icc a b) f (fun x => ((B F n).comp ((X-C a)*C ((b-a)⁻¹))).eval x) ε := by
  let F := fun t => f (a+(b-a)*t)
  have P : ContinuousOn F (Icc 0 1) := p.comp (by fun_prop) (by
    intro x hx
    constructor <;> dsimp <;> nlinarith [hx.1,hx.2])
  obtain ⟨N,H,T⟩ := theorem_5_4_15 P he
  refine ⟨P,N,H,fun n hn x hx => ?_⟩
  have u : 0 < b-a := sub_pos.mpr l
  have t := T n hn ((x-a)/(b-a)) ⟨div_nonneg (sub_nonneg.mpr hx.1) u.le,
    div_le_one_of_le₀ (by linarith [hx.2]) u.le⟩
  have e : F ((x-a)/(b-a)) = f x := by unfold F; congr 1; field_simp; ring
  rw [e,div_eq_mul_inv] at t
  simpa [eval_comp] using t

theorem p157_l04 (a b : ℝ) (n : ℕ) :
    (a+b)^n = ∑ k ∈ Finset.range (n+1), a^k*b^(n-k)*(n.choose k : ℝ) := add_pow _ _ _
theorem exercise_5_4_15 (n : ℕ) : B (fun _ => 1) n = 1 := by
  simpa [B,p155_l29] using bernsteinPolynomial.sum ℝ n
theorem exercise_5_4_16 (hn : 0 < n) : B id n = X := by
  have e : B id n = C ((n:ℝ)⁻¹) * (∑ k ∈ Finset.range (n+1), k • bernsteinPolynomial ℝ n k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [div_eq_mul_inv,nsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm]
  rw [e,bernsteinPolynomial.sum_smul,nsmul_eq_mul,← mul_assoc,← map_natCast (C : ℝ →+* ℝ[X]),
    ← map_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul]
theorem exercise_5_4_17 (hn : 0 < n) :
    B square n = C (1-1/(n:ℝ))*X^2 + C (1/(n:ℝ))*X := by
  have e : B square n = C (((n:ℝ)^2)⁻¹) *
      ((∑ k ∈ Finset.range (n+1), (k*(k-1)) • bernsteinPolynomial ℝ n k) +
        ∑ k ∈ Finset.range (n+1), k • bernsteinPolynomial ℝ n k) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← add_smul,show k*(k-1)+k=k^2 by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring]
    simp [square,div_pow,div_eq_mul_inv,nsmul_eq_mul,mul_pow,inv_pow,map_pow,mul_assoc,mul_left_comm,mul_comm]
  have q : ((n*(n-1):ℕ):ℝ) = n*((n:ℝ)-1) := by rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one]
  have u : ((n:ℝ)^2)⁻¹*(n*(n-1:ℕ):ℕ) = 1-1/(n:ℝ) := by rw [q]; field_simp
  have v : ((n:ℝ)^2)⁻¹*n = 1/(n:ℝ) := by field_simp
  rw [e,bernsteinPolynomial.sum_mul_smul,bernsteinPolynomial.sum_smul,nsmul_eq_mul,nsmul_eq_mul,
    mul_add,← mul_assoc,← mul_assoc _ _ X,← map_natCast (C : ℝ →+* ℝ[X]) (n*(n-1)),
    ← map_natCast (C : ℝ →+* ℝ[X]) n,← map_mul,← map_mul,u,v]
theorem p157_l03 : (B (fun _ => 1) 1,B (fun _ => 1) 2,B (fun _ => 1) 3) = (1,1,1) ∧
    (B id 1,B id 2,B id 3) = (X,X,X) ∧
    (B square 1,B square 2,B square 3) =
      (X,C (1/2)*X^2+C (1/2)*X,C (2/3)*X^2+C (1/3)*X) := by
  norm_num [exercise_5_4_15,exercise_5_4_16,exercise_5_4_17]

abbrev NoFixedDegree := @p155_l17
abbrev Weierstrass := @theorem_5_4_14
abbrev SamplePolynomial := @p155_l29
abbrev SampleFormula := @p155_l31
abbrev DegreeBound := @p155_l34
abbrev MissingFactorial := @p155_l38_counterexample
abbrev FactorialFormula := @p155_l38_corrected
abbrev BernsteinApproximation := @theorem_5_4_15
abbrev RescaledBernstein := @p156_l09
abbrev BinomialHint := @p157_l04
abbrev BernsteinConstant := @exercise_5_4_15
abbrev BernsteinLinear := @exercise_5_4_16
abbrev BernsteinQuadratic := @exercise_5_4_17
abbrev FirstThreeBernsteins := @p157_l03

end
end Bartle.RealAnalysis.Chapter05
