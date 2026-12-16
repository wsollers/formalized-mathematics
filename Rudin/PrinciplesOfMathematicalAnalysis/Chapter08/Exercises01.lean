import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real
open scoped ContDiff

theorem helper_flat (n : ℕ) : iteratedDeriv n expNegInvGlue 0 = 0 := by
  have H : EqOn expNegInvGlue (fun _ => 0) (Iic 0) := fun _ h => expNegInvGlue.zero_of_nonpos h
  have C : ContDiff ℝ n expNegInvGlue := expNegInvGlue.contDiff
  have U := uniqueDiffOn_Iic (0:ℝ)
  have A := iteratedDerivWithin_congr (n := n) H (show (0:ℝ) ∈ Iic 0 by simp)
  rw [iteratedDerivWithin_eq_iteratedDeriv U C.contDiffAt (by simp),
    iteratedDerivWithin_eq_iteratedDeriv U contDiffAt_const (by simp)] at A
  rw [A]
  cases n
  · simp
  · rw [iteratedDeriv_succ']
    simp
noncomputable abbrev GlueVanishesToAllOrders := @helper_flat

theorem exercise_8_1 :
    let f := fun x : ℝ => if x ≠ 0 then exp (-1/x^2) else 0
    ContDiff ℝ ∞ f ∧ ∀ n : ℕ, iteratedDeriv n f 0 = 0 := by
  intro f
  have F : f = expNegInvGlue ∘ (fun x : ℝ => x^2) := by
    ext x
    by_cases H : x = 0
    · simp [H,f,expNegInvGlue.zero]
    · simp [f,H,expNegInvGlue,not_le.mpr (sq_pos_of_ne_zero H),neg_div]
  rw [F]
  constructor
  · exact expNegInvGlue.contDiff.comp (by fun_prop)
  intro n
  have C : ContDiff ℝ n expNegInvGlue := expNegInvGlue.contDiff
  have D : ContDiff ℝ n (fun x : ℝ => x^2) := by fun_prop
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition C.contDiffAt D.contDiffAt le_rfl]
  simp [helper_flat]
noncomputable abbrev FlatExponential := @exercise_8_1

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
