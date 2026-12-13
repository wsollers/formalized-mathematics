import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Polynomials

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Polynomial

def exercise_7_23_polynomial : ℕ → Polynomial ℝ
  | 0 => 0
  | n+1 => let p := exercise_7_23_polynomial n
           p + Polynomial.C (2:ℝ)⁻¹ * (Polynomial.X^2 - p^2)
noncomputable abbrev AbsIterate := @exercise_7_23_polynomial

theorem exercise_7_23_identity (n : ℕ) (x : ℝ) :
    |x| - (AbsIterate (n+1)).eval x =
    (|x| - (AbsIterate n).eval x) * (1 - (|x| + (AbsIterate n).eval x)/2) := by
  simp only [AbsIterate,exercise_7_23_polynomial,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  nlinarith [sq_abs x]
noncomputable abbrev AbsIterationError := @exercise_7_23_identity

theorem exercise_7_23_bounds (hx : |x| ≤ 1) (n : ℕ) :
    let p := (AbsIterate n).eval x
    let q := (AbsIterate (n+1)).eval x
    0 ≤ p ∧ p ≤ q ∧ q ≤ |x| ∧
    |x| - p ≤ |x| * (1-|x|/2)^n ∧ |x| * (1-|x|/2)^n < 2/(n+1:ℝ) := by
  have R (k : ℕ) : 0 ≤ (AbsIterate k).eval x ∧ (AbsIterate k).eval x ≤ |x| ∧
      |x| - (AbsIterate k).eval x ≤ |x| * (1-|x|/2)^k := by
    induction k with
    | zero => simp [AbsIterate,exercise_7_23_polynomial,abs_nonneg]
    | succ k ih =>
      obtain ⟨P,Q,E⟩ := ih
      rw [exercise_7_23_identity,pow_succ,← mul_assoc]
      have A := exercise_7_23_identity k x
      refine ⟨by nlinarith [sq_nonneg ((AbsIterate k).eval x)],?_,?_⟩
      · nlinarith [mul_nonneg (sub_nonneg.mpr Q)
          (show 0 ≤ 1-(|x|+(AbsIterate k).eval x)/2 by linarith)]
      exact mul_le_mul E (by linarith) (by linarith) ((sub_nonneg.mpr Q).trans E)
  have L := R n
  have U := R (n+1)
  have A := exercise_7_23_identity n x
  refine ⟨L.1,?_,U.2.1,L.2.2,?_⟩
  · nlinarith [L.1,L.2.1,abs_nonneg x]
  have D : (1+n*|x|/2)*(1-|x|/2)^n ≤ 1 := by
    clear L U A
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; push_cast
      have W : (1+((n:ℝ)+1)*|x|/2)*(1-|x|/2) ≤ 1+n*|x|/2 := by
        nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg |x|)]
      have B := mul_le_mul_of_nonneg_right W (pow_nonneg (show 0 ≤ 1-|x|/2 by linarith) n)
      linarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos (show 0 < 2-|x| by linarith) (pow_pos (show 0 < 1-|x|/2 by linarith) n)]
noncomputable abbrev AbsIterationBounds := @exercise_7_23_bounds

theorem exercise_7_23 : TendstoUniformlyOn (fun n x => (AbsIterate n).eval x)
    abs atTop (Icc (-1:ℝ) 1) := by
  have T : Tendsto (fun n : ℕ => 2/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (lt_add_one _).le)
      tendsto_natCast_atTop_atTop)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [T.eventually (gt_mem_nhds he)] with n hn t ht
  obtain ⟨_,p,q,r,s⟩ := exercise_7_23_bounds (abs_le.mpr ht) n
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (p.trans q))]
  exact r.trans_lt (s.trans hn)
noncomputable abbrev AbsoluteValueIteration := @exercise_7_23
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
