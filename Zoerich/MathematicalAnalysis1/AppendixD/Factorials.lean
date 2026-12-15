import Zoerich.MathematicalAnalysis1.AppendixD.InversePowers
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace Zoerich.MathematicalAnalysis1.AppendixD
noncomputable section
open Finset Real Filter intervalIntegral Stirling
open scoped Topology

def logarithm : Jet
  | 0 => Real.log
  | i+1 => reciprocal i

lemma log_deriv (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logarithm i) (logarithm (i+1) x) x := by
  cases i with
  | zero => simpa [logarithm, reciprocal] using Real.hasDerivAt_log hx.ne'
  | succ i => exact reciprocal_deriv i hx

def logTerm (i : ℕ) (x : ℝ) :=
  (bernoulli (2*i+2) : ℝ) / ((2*i+2 : ℝ)*(2*i+1)*x^(2*i+1))

lemma log_term (i : ℕ) (x : ℝ) :
    B (2*i+2)*logarithm (2*i+1) x = logTerm i x := by
  unfold B logTerm
  rw [logarithm, reciprocal, alt_even, Nat.factorial_succ (2*i+1), Nat.factorial_succ (2*i)]
  push_cast
  rw [show 2*(i : ℝ)+1+1 = 2*i+2 by ring]
  field_simp; ring

def sigma := Real.log (√(2*π))
def centeredLog (n : ℕ) := Real.log n.factorial - n * Real.log n + n - Real.log n/2

theorem p596_l76 : Tendsto centeredLog atTop (𝓝 sigma) := by
  have e : sigma = log (√π) + log 2/2 := by
    rw [sigma, log_sqrt (by positivity), log_mul (by positivity) pi_pos.ne',
      log_sqrt pi_pos.le]; ring
  rw [e]
  apply ((tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const (log 2/2)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n : ℝ) ≠ 0 := by positivity
  simp only [centeredLog, log_stirlingSeq_formula, log_mul (by norm_num : (2 : ℝ) ≠ 0) p,
    log_div p (exp_pos 1).ne', log_exp]
  ring
abbrev IdentifyStirlingConstant := @p596_l76

lemma centered_step (n : ℕ) :
    centeredLog (n+1) - centeredLog n = increment logarithm n := by
  unfold increment centeredLog
  rw [show logarithm 0 = Real.log from rfl, integral_log, Nat.factorial_succ,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_succ]
  ring

theorem p596_l62 (n : ℕ) :
    (∑ k ∈ range n, log (k+1 : ℝ)) = log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), Nat.cast_succ, add_comm]
abbrev SumLogToFactorial := @p596_l62

theorem problem_d_6_6_d_corrected {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 1 ∧
      (∑ k ∈ range n, log (k+1 : ℝ)) = n*log n - n + sigma + log n/2 +
        (∑ i ∈ range m, logTerm i n) + φ*logTerm m n := by
  have sign (i : ℕ) (x : ℝ) (hx : (n : ℝ) ≤ x) :
      0 < (-1 : ℝ)*logarithm (2*i+2) x := by
    have p := (show 0 < (n : ℝ) by positivity).trans_le hx
    rw [logarithm, reciprocal, pow_succ (-1 : ℝ) (2*i), alt_even]
    simp only [one_mul, neg_mul, neg_div, neg_neg]
    positivity
  obtain ⟨φ,u,v,e⟩ := bracket logarithm centeredLog sigma (-1) n m
    (fun k hk j => jet_from_derivatives _ _ _ fun i x hx =>
      log_deriv i ((show 0 < (k : ℝ) by exact_mod_cast hn.trans_le hk).trans_le hx))
    sign (fun k _ => centered_step k) p596_l76
    (fun i => (reciprocal_vanish (2*i)).comp tendsto_natCast_atTop_atTop)
  refine ⟨φ,u,v,?_⟩
  rw [p596_l62]
  simp only [edge, log_term, centeredLog] at e
  linarith
abbrev LogFactorialAlternatingRemainder := @problem_d_6_6_d_corrected

-- Already at m = 1, comparing n = 1 and n = 2 cancels any choice of σ.
theorem problem_d_6_6_d_obstruction :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ φ : ℝ, 0 < φ ∧ φ < 1 ∧
      log n.factorial = n*log n - n + C - log n/2 + logTerm 0 n - φ*logTerm 1 n := by
  rintro ⟨C,h⟩
  obtain ⟨a,ha,ha',e⟩ := h 1 (by decide)
  obtain ⟨b,hb,hb',r⟩ := h 2 (by decide)
  norm_num [logTerm, bernoulli, Nat.factorial] at e r
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
abbrev NoConstantFixesNegativeHalfLog := @problem_d_6_6_d_obstruction

theorem p596_l71_obstruction :
    ¬ ∃ φ : ℝ, 0 < φ ∧ φ < 1 ∧
      log (1 : ℝ) = -1 + sigma + logTerm 0 1 - φ*logTerm 1 1 := by
  rintro ⟨a,ha,_,e⟩
  obtain ⟨b,hb,_,r⟩ := problem_d_6_6_d_corrected (n := 1) (by decide) 1
  norm_num [logTerm, bernoulli] at e r
  linarith
abbrev FirstOmittedLogTermSign := @p596_l71_obstruction

theorem p596_l79 {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 1 ∧
      (n.factorial : ℝ) = √(2*π*n) * (n / exp 1)^n *
        exp ((∑ i ∈ range m, logTerm i n) + φ*logTerm m n) := by
  obtain ⟨φ,u,v,e⟩ := problem_d_6_6_d_corrected hn m
  refine ⟨φ,u,v,?_⟩
  rw [p596_l62] at e
  apply Real.log_injOn_pos (by exact (show 0 < (n.factorial : ℝ) by positivity))
    (by exact (show 0 < √(2*π*n) * (n / exp 1)^n *
      exp ((∑ i ∈ range m, logTerm i n) + φ*logTerm m n) by positivity))
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity),
    log_sqrt (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity), log_exp, e, sigma, log_sqrt (by positivity)]
  ring
abbrev ExponentiateLogExpansion := @p596_l79

abbrev p596_l80 := Stirling.factorial_isEquivalent_stirling
abbrev StirlingLeadingEquivalent := @p596_l80

end
end Zoerich.MathematicalAnalysis1.AppendixD
