import Zorich.MathematicalAnalysis1.Chapter06.Substitution
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Real Polynomial intervalIntegral MeasureTheory

private def moment (k : ℕ) := ∫ t in (0:ℝ)..π, cos t ^ k

private lemma moment_odd {k : ℕ} (h : Odd k) : moment k = 0 := by
  have A := integral_comp_sub_left (a := 0) (b := π) (fun t => cos t ^ k) π
  simp only [cos_pi_sub,h.neg_pow,sub_self,sub_zero,intervalIntegral.integral_neg] at A
  unfold moment; linarith

private def shape (n k : ℕ) : ℝ[X] := (X^2-C 1)^(k/2)*X^(n-k)

private lemma shape_top {n k : ℕ} (h : k ≤ n) (e : Even k) :
    (shape n k).natDegree = n ∧ (shape n k).coeff n = 1 := by
  have L : Monic ((X:ℝ[X])^2-C 1) := monic_X_pow_sub_C 1 (by decide)
  have A := L.pow (k/2)
  have B : Monic ((X:ℝ[X])^(n-k)) := monic_X.pow _
  have D : (shape n k).natDegree = n := by
    rw [shape,A.natDegree_mul B,L.natDegree_pow,natDegree_X_pow_sub_C,natDegree_X_pow]
    obtain ⟨j,rfl⟩ := e
    omega
  have top : (shape n k).coeff (shape n k).natDegree = 1 := by
    rw [coeff_natDegree]; exact A.mul B
  rw [D] at top
  exact ⟨D,top⟩

-- 393:4-14 exercise LegendreMoment | Odd moments vanish by reflection. The monic even shapes contribute nonnegatively at degree n, with a positive zeroth contribution.
theorem exercise_6_3_8_a (n : ℕ) :
    ∃ P : ℝ[X], P.natDegree = n ∧ ∀ x : ℝ, 1 < x →
      P.eval x = (1/π)*(∫ t in (0:ℝ)..π, (x+√(x^2-1)*cos t)^n) := by
  let term (k : ℕ) := C ((1/π)*moment k*n.choose k) * shape n k
  let P := ∑ k ∈ Finset.range (n+1), term k
  refine ⟨P,le_antisymm ?_ ?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    have l := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rcases Nat.even_or_odd k with e|e
    · exact (natDegree_C_mul_le _ _).trans (shape_top l e).1.le
    · simp [term,moment_odd e]
  · apply le_natDegree_of_ne_zero
    apply ne_of_gt
    unfold P
    rw [finsetSum_coeff]
    apply Finset.sum_pos'
    · intro k hk
      rcases Nat.even_or_odd k with e|e
      · have p : 0 ≤ moment k :=
          integral_nonneg pi_pos.le fun t _ => e.pow_nonneg _
        simp only [term]; rw [coeff_C_mul,(shape_top (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) e).2]
        positivity
      · simp [term,moment_odd e]
    · refine ⟨0,Finset.mem_range.mpr n.succ_pos,?_⟩
      simp only [term]; rw [coeff_C_mul,(shape_top (Nat.zero_le n) (show Even 0 from ⟨0,rfl⟩)).2]
      simp [moment,pi_pos.ne',pi_pos] <;> positivity
  · intro x hx
    have H (t : ℝ) : (x+√(x^2-1)*cos t)^n =
        ∑ k ∈ Finset.range (n+1), (√(x^2-1)^k * x^(n-k) * n.choose k) * cos t^k := by
      rw [add_comm,add_pow]
      apply Finset.sum_congr rfl; intro k _
      rw [mul_pow]; ring
    unfold P
    simp_rw [H]
    rw [eval_finsetSum,intervalIntegral.integral_finsetSum (fun i _ => by apply Continuous.intervalIntegrable; fun_prop),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [term]; rw [intervalIntegral.integral_const_mul,eval_mul,eval_C]
    change _ = 1/π * (_ * moment k)
    rcases Nat.even_or_odd k with e|e
    · have E : √(x^2-1)^k = (x^2-1)^(k/2) := by
        have k' : 2*(k/2) = k := by obtain ⟨j,rfl⟩ := e; omega
        exact (congrArg (fun i : ℕ => √(x^2-1)^i) k'.symm).trans
          (by rw [pow_mul,sq_sqrt (by nlinarith : 0 ≤ x^2-1)])
      simp only [E,shape,eval_mul,eval_pow,eval_X,eval_sub,eval_C]; ring
    · simp [moment_odd e]

private lemma twice_atan (u : ℝ) :
    sin (2*arctan u) = 2*u/(1+u^2) ∧ cos (2*arctan u) = 2/(1+u^2)-1 := by
  constructor
  · rw [sin_two_mul,sin_arctan,cos_arctan]; field_simp; rw [sq_sqrt (by positivity : (0:ℝ) ≤ 1+u^2)]
  · rw [cos_two_mul,cos_sq_arctan]; ring

-- 393:15-23 correction ReciprocalLegendre | The transformed Jacobian contributes one more reciprocal factor, hence exponent n+1.
theorem exercise_6_3_8_b_corrected (n : ℕ) {x : ℝ} (hx : 1 < x) :
    (1/π)*(∫ t in (0:ℝ)..π, (x+√(x^2-1)*cos t)^n) =
      (1/π)*(∫ t in (0:ℝ)..π, 1/(x-√(x^2-1)*cos t)^(n+1)) := by
  let s := √(x^2-1)
  have p : 0 < s := sqrt_pos.mpr (by nlinarith)
  have S : s^2 = x^2-1 := sq_sqrt (by nlinarith)
  let r := (x+1)/s
  have r1 : 1 < r := (one_lt_div p).mpr (by nlinarith)
  have rs : r*s = x+1 := div_mul_cancel₀ _ p.ne'
  have sr : (x-1)*r = s := by
    apply mul_right_cancel₀ p.ne'; rw [mul_assoc,rs]; nlinarith
  have pr : 0 < r^2-1 := by nlinarith
  have Xr : x = (r^2+1)/(r^2-1) := by
    apply (eq_div_iff pr.ne').mpr; linear_combination r*sr + rs
  have Sr : s = 2*r/(r^2-1) := by
    apply (eq_div_iff pr.ne').mpr; linear_combination r*rs + sr
  let φ (t : ℝ) := t+2*arctan (sin t/(r-cos t))
  have h (t : ℝ) : 0 < r-cos t := by linarith [cos_le_one t]
  have q (t : ℝ) : 0 < r^2+1-2*r*cos t := by
    nlinarith [sq_pos_of_pos (h t),sin_sq_add_cos_sq t,sq_nonneg (sin t)]
  have E (t : ℝ) : 1+(sin t/(r-cos t))^2 = (r^2+1-2*r*cos t)/(r-cos t)^2 := by
    field_simp [(h t).ne']; nlinarith [sin_sq_add_cos_sq t]
  have J (t : ℝ) : 1/(x-s*cos t) = (r^2-1)/(r^2+1-2*r*cos t) := by
    rw [Xr,Sr,div_mul_eq_mul_div,← sub_div,one_div,inv_div] <;> ring
  have D (t : ℝ) : HasDerivAt φ (1/(x-s*cos t)) t := by
    rw [J]
    have A := (hasDerivAt_sin t).div ((hasDerivAt_cos t).const_sub r) (h t).ne'
    convert! (hasDerivAt_id' t).add (A.arctan.const_mul 2) using 1
    simp only [Pi.div_apply]; rw [E]; field_simp [(q t).ne',(h t).ne']
    field_simp [show r^2+1-r*2*cos t ≠ 0 by nlinarith [q t]]
    nlinarith [sin_sq_add_cos_sq t]
  have W (t : ℝ) : cos (φ t) = (cos t*(r^2+1)-2*r)/(r^2+1-2*r*cos t) := by
    dsimp only [φ]; rw [cos_add,(twice_atan _).1,(twice_atan _).2,E]
    field_simp [(q t).ne',(h t).ne']
    ring_nf
    rw [show sin t^2 = 1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
    ring_nf
    field_simp [show 1-cos t*r*2+r^2 ≠ 0 by nlinarith [q t]] <;> ring
  have Y (t : ℝ) : x+s*cos (φ t) = 1/(x-s*cos t) := by
    rw [J,Xr,Sr,W]
    field_simp [pr.ne',(q t).ne']
    ring_nf
    field_simp [show 1-r*cos t*2+r^2 ≠ 0 by nlinarith [q t]] <;> ring
  have C : Continuous (fun t => 1/(x-s*cos t)) := by
    simp_rw [J]; exact continuous_const.div (by fun_prop) fun t => (q t).ne'
  have A := integral_comp_mul_deriv (a := 0) (b := π) (fun t _ => D t) C.continuousOn
    (show Continuous (fun t => (x+s*cos t)^n) by fun_prop)
  rw [show φ 0 = 0 by simp [φ],show φ π = π by simp [φ]] at A
  congr 1
  rw [← A]
  apply integral_congr
  intro t _
  change (x+s*cos (φ t))^n * (1/(x-s*cos t)) = 1/(x-s*cos t)^(n+1)
  rw [Y,← pow_succ,one_div_pow]

abbrev LegendreMoment := @exercise_6_3_8_a
abbrev ReciprocalLegendre := @exercise_6_3_8_b_corrected
end
end Zorich.MathematicalAnalysis1.Chapter06
