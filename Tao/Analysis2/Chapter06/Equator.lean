import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! An auxiliary obstruction for Remark 6.6.5. A nonvanishing
continuous function on the plane has a continuous logarithm.
On the circle a logarithm of the square map would accumulate
a change of 4π in its imaginary part during a single turn. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Complex

theorem noSquareExtension {g : ℂ → ℂ} (hc : Continuous g) (hn : ∀ z, g z ≠ 0)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → g z = z^2) : False := by
  haveI : ContractibleSpace (↥(univ : Set ℂ)) :=
    convex_univ.contractibleSpace univ_nonempty
  have hs : IsSimplyConnected (univ : Set ℂ) := by unfold IsSimplyConnected; infer_instance
  obtain ⟨L,hL,h⟩ := exists_continuousOn_eqOn_exp_comp hs isOpen_univ hc.continuousOn
    (by rintro ⟨z,_,hz⟩; exact hn z hz)
  have hl := continuousOn_univ.mp hL
  have he (z : ℂ) (hz : ‖z‖ = 1) : exp (L z) = z^2 := (h (mem_univ z)).trans (hg z hz)
  let u := fun t : ℝ => L (exp (t*I)) - (t*I + t*I) - L 1
  have hv (t : ℝ) : exp (u t) = 1 := by
    unfold u
    rw [exp_sub,exp_sub,he _ (norm_exp_ofReal_mul_I t),he _ (norm_one),exp_add,sq,one_pow,
      div_self (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)),div_one]
  have hp : 0 < Real.pi := Real.pi_pos
  have ha : (u 0).im = 0 := by simp [u]
  have hb : (u (2*Real.pi)).im = -4*Real.pi := by
    simp [u,exp_two_pi_mul_I]
    ring
  have hi : Continuous (fun t => (u t).im) := by unfold u; fun_prop
  have hm : -Real.pi ∈ Icc (u (2*Real.pi)).im (u 0).im := by
    rw [ha,hb]
    constructor <;> linarith
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 2*Real.pi by linarith)
    hi.continuousOn hm
  have hr := congrArg Complex.re (hv t)
  change (u t).im = -Real.pi at ht
  rw [exp_re,ht,Real.cos_neg,Real.cos_pi,one_re] at hr
  linarith [Real.exp_pos (u t).re]

end

end Tao.Analysis2.Chapter06
