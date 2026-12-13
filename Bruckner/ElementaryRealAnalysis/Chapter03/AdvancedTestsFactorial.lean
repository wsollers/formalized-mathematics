import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsGauss
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Example 3.40, including the initial term at zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Real Advanced
open scoped Topology

namespace Advanced

noncomputable abbrev factorialTerm (n : ℕ) : ℝ :=
  (n : ℝ) ^ n / (exp 1 ^ n * n.factorial)

lemma factorialTerm_pos (n : ℕ) : 0 < factorialTerm n := by
  cases n with
  | zero => simp [factorialTerm]
  | succ n =>
    have := Nat.factorial_pos (n + 1)
    unfold factorialTerm
    positivity

lemma log_quadratic :
    Tendsto (fun x : ℝ => (x - log (1 + x)) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  apply HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun x => 1 - 1 / (1 + x)) (g' := fun x => 2 * x)
  · filter_upwards [hp] with x hx
    exact (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log (by dsimp; positivity))
  · filter_upwards with x
    simpa using hasDerivAt_pow 2 x
  · filter_upwards [hp] with x hx using (mul_pos zero_lt_two hx).ne'
  · simpa using ht.sub ((ht.const_add 1).log (by norm_num))
  · simpa using ht.pow 2
  · have h : Tendsto (fun x : ℝ => 1 / (2 * (1 + x))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
        ((ht.const_add 1).const_mul 2) (by norm_num)
    apply h.congr'
    filter_upwards [hp] with x hx
    field_simp
    <;> ring

noncomputable abbrev factorialLog (n : ℕ) : ℝ := 1 - index n * logStep n

lemma factorialLog_pos (n : ℕ) : 0 < factorialLog n := by
  have hp := index_pos n
  have h := log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / index n)
    (by linarith [one_div_pos.mpr hp])
  have h' : logStep n < 1 / index n := by unfold logStep; linarith
  rw [factorialLog, sub_pos, mul_comm]
  exact (lt_div_iff₀ hp).mp h'

lemma factorialLog_half :
    Tendsto (fun n => index n * factorialLog n) atTop (𝓝 (1 / 2)) := by
  apply (log_quadratic.comp (tendsto_inv_atTop_nhdsGT_zero.comp index_top)).congr'
  filter_upwards with n
  have hp := index_pos n
  simp only [Function.comp_apply, factorialLog, logStep, one_div]
  field_simp
  <;> ring

lemma factorialLog_zero : Tendsto factorialLog atTop (𝓝 0) := by
  apply (factorialLog_half.div_atTop index_top).congr'
  filter_upwards with n
  exact mul_div_cancel_left₀ _ (index_pos n).ne'

lemma factorialLog_ratio (n : ℕ) :
    factorialTerm (n + 1) / factorialTerm (n + 1 + 1) = exp (factorialLog n) := by
  have hp := index_pos n
  have hf : 0 < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hlog : exp (index n * logStep n) = ((index n + 1) / index n) ^ (n + 1) := by
    have hi : index n = ((n + 1 : ℕ) : ℝ) := by simp [index]
    rw [show index n * logStep n = ((n + 1 : ℕ) : ℝ) * logStep n by rw [← hi],
      exp_nat_mul, logStep, exp_log (by positivity)]
    congr 1
    field_simp
  rw [factorialLog, exp_sub, hlog, div_pow]
  unfold factorialTerm
  rw [Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add (n + 1) 1, Nat.cast_one,
    show ((n + 1 : ℕ) : ℝ) = index n by simp [index], pow_succ (index n + 1) (n + 1),
    pow_succ (exp 1) (n + 1)]
  field_simp
  <;> ring

end Advanced

theorem example_3_40 :
    Tendsto (ratio factorialTerm) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (factorialTerm n / factorialTerm (n + 1) - 1))
      atTop (𝓝 (1 / 2)) ∧ ¬ ∃ s, OrderedSum factorialTerm s := by
  have hz : Tendsto factorialLog atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨factorialLog_zero, .of_forall factorialLog_pos⟩
  have hs : Tendsto (fun n => (factorialLog n)⁻¹ * (exp (factorialLog n) - 1))
      atTop (𝓝 1) := by
    simpa only [Function.comp_apply, zero_add, exp_zero, smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right.comp hz
  have hr : Tendsto (raabe (fun n => factorialTerm (n + 1))) atTop (𝓝 (1 / 2)) := by
    have ht := factorialLog_half.mul hs
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards with n
    rw [raabe, factorialLog_ratio]
    have hp := factorialLog_pos n
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have ht : Tendsto (fun n => exp (factorialLog n)) atTop (𝓝 1) := by
      simpa using (Real.continuous_exp.tendsto 0).comp factorialLog_zero
    have ht' := ht.inv₀ one_ne_zero
    rw [inv_one] at ht'
    apply ht'.congr'
    filter_upwards with n
    rw [← factorialLog_ratio, inv_div, ratio]
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [raabe, index, Nat.cast_add, Nat.cast_one] using hr
  · rw [theorem_3_11 _ 1]
    simpa only [Nat.add_comm 1] using
      (theorem_3_39 (fun n => factorialTerm_pos (n + 1)) hr).2 (by norm_num)

abbrev FactorialRaabeHalfDivergence := example_3_40

end Bruckner.ElementaryRealAnalysis.Chapter03
