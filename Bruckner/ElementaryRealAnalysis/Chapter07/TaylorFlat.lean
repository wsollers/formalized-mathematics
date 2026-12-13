import Bruckner.ElementaryRealAnalysis.Chapter07.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! §7.12, Exercise 6 (PDF 493 / printed 471). Flatness does not give convergence
of the Taylor polynomials on any fixed nondegenerate interval about zero. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set TaylorAux
open scoped Topology

def p493_l19 (x : ℝ) : ℝ := if x ≠ 0 then Real.exp (-1 / x ^ 2) else 0

abbrev FlatExponential := p493_l19

private theorem flatComposition : FlatExponential = expNegInvGlue ∘ (fun x : ℝ => x ^ 2) := by
  funext x
  by_cases hx : x = 0
  · simp [FlatExponential, p493_l19, hx]
  · simp [FlatExponential, p493_l19, hx, expNegInvGlue, not_le.mpr (sq_pos_of_ne_zero hx),
      neg_div, one_div]

private theorem glueJet (k : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv k (fun t => p.eval t⁻¹ * expNegInvGlue t) 0 = 0 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',
      funext (fun t => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p t).deriv)]
    exact ih _

private theorem flatJet (k : ℕ) : iteratedDeriv k FlatExponential 0 = 0 := by
  have hg (m : ℕ) : iteratedDeriv m expNegInvGlue 0 = 0 := by
    simpa only [Polynomial.eval_one, one_mul] using glueJet m 1
  have hc : ContDiff ℝ k expNegInvGlue := expNegInvGlue.contDiff
  have hs : ContDiff ℝ k (fun x : ℝ => x ^ 2) := by fun_prop
  rw [flatComposition, iteratedDeriv_comp_eq_sum_orderedFinpartition
    hc.contDiffAt hs.contDiffAt le_rfl]
  exact Finset.sum_eq_zero fun c _ => by simp [hg]

theorem exercise_7_12_6_a (k : ℕ) :
    (∀ x, HasDerivAt (iteratedDeriv k FlatExponential)
      (iteratedDeriv (k + 1) FlatExponential x) x) ∧ iteratedDeriv k FlatExponential 0 = 0 := by
  have hs : ContDiff ℝ (k + 1 : ℕ) FlatExponential := by
    rw [flatComposition]
    have hg : ContDiff ℝ (k + 1 : ℕ) expNegInvGlue := expNegInvGlue.contDiff
    exact hg.comp (by fun_prop)
  exact ⟨fun x => ofSmooth hs k le_rfl x (mem_univ _), flatJet k⟩

abbrev AllDerivativesOfFlatExponential := exercise_7_12_6_a

theorem exercise_7_12_6_b (n : ℕ) : TaylorPolynomial FlatExponential n 0 = fun _ => 0 := by
  funext x
  rw [p489_l19]
  exact Finset.sum_eq_zero fun k _ => by rw [(exercise_7_12_6_a k).2, zero_div, zero_mul]

abbrev FlatExponentialHasZeroTaylorPolynomial := exercise_7_12_6_b

theorem exercise_7_12_6_c (n : ℕ) (x : ℝ) :
    (∃ z, (z ∈ uIoo 0 x ∨ (0 = x ∧ z = 0)) ∧
      TaylorRemainder FlatExponential n 0 x =
        iteratedDeriv (n + 1) FlatExponential z / ((n + 1).factorial : ℝ) * x ^ (n + 1)) ∧
    TaylorRemainder FlatExponential n 0 x = FlatExponential x ∧
    (x ≠ 0 → |TaylorRemainder FlatExponential n 0 x| = Real.exp (-1 / x ^ 2)) := by
  have hj : Jet FlatExponential n univ := fun k _ y _ => (exercise_7_12_6_a k).1 y
  have he : TaylorRemainder FlatExponential n 0 x = FlatExponential x := by
    rw [TaylorRemainder, p490_l29, exercise_7_12_6_b, sub_zero]
  refine ⟨?_, he, fun hx => ?_⟩
  · simpa only [sub_zero] using
      theorem_7_43 isOpen_univ ordConnected_univ hj (mem_univ 0) (mem_univ x)
  · rw [he, FlatExponential, p493_l19, if_pos hx, abs_of_pos (Real.exp_pos _)]

abbrev FlatExponentialLagrangeError := exercise_7_12_6_c

/-- The point and the positive tolerance are chosen *before* the degree.
This is not a denial that shrinking the interval makes the zero approximation good. -/
theorem p493_l29 {I : Set ℝ} (hI : I.Nontrivial) :
    ∃ x ∈ I, x ≠ 0 ∧ ¬ Tendsto (fun n => TaylorPolynomial FlatExponential n 0 x)
      atTop (𝓝 (FlatExponential x)) ∧
      ∃ ε > 0, ∀ n, ε ≤ |TaylorRemainder FlatExponential n 0 x| := by
  obtain ⟨x, hx, hne⟩ := hI.exists_ne 0
  refine ⟨x, hx, hne, ?_, Real.exp (-1 / x ^ 2), Real.exp_pos _, fun n =>
    ((exercise_7_12_6_c n x).2.2 hne).ge⟩
  intro h
  have h₀ : Tendsto (fun n => TaylorPolynomial FlatExponential n 0 x) atTop (𝓝 0) := by
    simp only [exercise_7_12_6_b]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique h h₀
  rw [FlatExponential, p493_l19, if_pos hne] at he
  exact (Real.exp_pos _).ne' he

abbrev NoTaylorConvergenceOnNontrivialIntervals := @p493_l29

end Bruckner.ElementaryRealAnalysis.Chapter07
