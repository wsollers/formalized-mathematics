import Lebl.BasicAnalysis1.Chapter05.Logarithm
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Real Filter
open scoped Topology

-- Center the harmonic remainder. The first symmetric log approximation
-- bounds its next increment by a telescoping difference of inverse squares.
def centered (n : ℕ) : ℝ := harmonic n - log n - 1/(2*n)
def allowance (n : ℕ) : ℝ := 1/(8*(n:ℝ)^2)

theorem centeredStep (n : ℕ) (hn : 0 < n) :
    centered n ≤ centered (n+1) ∧
    centered (n+1)+allowance (n+1) ≤ centered n+allowance n := by
  let x : ℝ := n
  have p : 0 < x := by unfold x; exact_mod_cast hn
  let t := 1/(2*x+1)
  have i : 0 < t := by unfold t; positivity
  have j : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).mpr (by linarith)
  have d : (1+t)/(1-t) = (x+1)/x := by
    rw [div_eq_div_iff (by linarith) p.ne']
    unfold t; field_simp; ring
  have l := sum_range_le_log_div i.le j 1
  have r := log_div_le_sum_range_add i.le j 1
  rw [d,log_div (by positivity) p.ne'] at l r
  norm_num at l r
  have e : 2*(t+t^3/(1-t^2)) = 1/(2*x)+1/(2*(x+1)) := by
    rw [show 1-t^2 = 4*x*(x+1)/(2*x+1)^2 by unfold t; field_simp; ring]
    unfold t; field_simp; ring
  have w : 1/(2*x)+1/(2*(x+1))-2*t ≤ 1/(8*x^2)-1/(8*(x+1)^2) := by
    unfold t; field_simp; nlinarith
  have k : centered (n+1)-centered n =
      1/(2*x)+1/(2*(x+1))-(log (x+1)-log x) := by
    unfold centered x
    rw [harmonic_succ]
    push_cast
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp; ring
  have u : allowance n-allowance (n+1) = 1/(8*x^2)-1/(8*(x+1)^2) := by
    simp [allowance,x]
  constructor <;> linarith

theorem p212_l75 : |eulerMascheroniConstant-0.5772| < 0.00005 := by
  have bounds (n : ℕ) (h : 64 ≤ n) :
      centered 64 ≤ centered n ∧ centered n+allowance n ≤ centered 64+allowance 64 := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hn ih =>
      have t := centeredStep n (by omega)
      exact ⟨ih.1.trans t.1,t.2.trans ih.2⟩
  have u : Tendsto centered atTop (𝓝 eulerMascheroniConstant) := by
    have i := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 2)
    unfold centered
    simpa [one_div,Function.comp_def,Pi.sub_def] using exercise_5_4_6_b.sub (tendsto_inv_atTop_zero.comp i)
  have v : Tendsto allowance atTop (𝓝 0) := by
    have i := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).pow 2
    unfold allowance
    simpa [one_div,mul_inv_rev,div_eq_mul_inv, mul_comm] using i.div_const 8
  have l := ge_of_tendsto u ((eventually_ge_atTop 64).mono fun _ h => (bounds _ h).1)
  have r := le_of_tendsto (u.add v) ((eventually_ge_atTop 64).mono fun _ h => (bounds _ h).2)
  have j : log 64 = 6*log 2 := by
    have w := log_pow 2 6
    norm_num at w
    exact w
  norm_num [centered,allowance,harmonic,Finset.sum_range_succ,j] at l r
  rw [abs_lt]
  constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]
abbrev EulerConstantFourDecimals := p212_l75

end Lebl.BasicAnalysis1.Chapter05
