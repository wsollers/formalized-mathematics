import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.SideDerivatives
import Mathlib.Analysis.Calculus.Taylor

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def definition_5_14 (u : ℝ → V) (s : Set ℝ) : ℕ → ℝ → Prop
  | 0, t => t ∈ s
  | n+1, t => t ∈ s ∧ (∀ᶠ y in 𝓝[s] t, definition_5_14 u s n y) ∧
    DifferentiableWithinAt ℝ (iteratedDerivWithin n u s) s t
noncomputable abbrev HigherDerivativeExistsOnRelativeNeighborhood := @definition_5_14

theorem definition_5_14_succ (u : ℝ → V) (s : Set ℝ) (n : ℕ)
    (h : definition_5_14 u s (n+1) x) :
    HasDerivWithinAt (iteratedDerivWithin n u s) (iteratedDerivWithin (n+1) u s x) s x := by
  rw [iteratedDerivWithin_succ]
  exact h.2.2.hasDerivWithinAt
noncomputable abbrev DerivativeOfPrecedingOrder := @definition_5_14_succ

theorem definition_5_14_interval (u : ℝ → V) (s : Set ℝ) (n : ℕ) (hs : UniqueDiffOn ℝ s)
    (hd : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k u s) s)
    (hc : ContinuousOn (iteratedDerivWithin n u s) s) : ContDiffOn ℝ n u s := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs).mpr
  refine ⟨fun k hk => ?_,hd⟩
  rcases hk.eq_or_lt with rfl|h
  · exact hc
  exact (hd k h).continuousOn
noncomputable abbrev HighestContinuousDerivativeGivesSmoothnessThroughOrder := @definition_5_14_interval

theorem theorem_5_15_polynomial (u : ℝ → V) (s : Set ℝ) (n : ℕ) (α β : ℝ) :
    taylorWithinEval u n s α β =
      ∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹*(β-α)^k) • iteratedDerivWithin k u s α :=
  taylor_within_apply _ _ _ _ _
noncomputable abbrev TaylorPolynomialCoefficients := @theorem_5_15_polynomial

theorem theorem_5_15 {n : ℕ} (h : a ≠ b) (hc : ContDiffOn ℝ n f (uIcc a b))
    (hd : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a b)) (uIoo a b)) :
    ∃ t ∈ uIoo a b, f b = taylorWithinEval f n (uIcc a b) a b +
      iteratedDerivWithin (n+1) f (uIcc a b) t / (n+1).factorial * (b-a)^(n+1) := by
  obtain ⟨t,ht,k⟩ := taylor_mean_remainder_lagrange h hc hd
  refine ⟨t,ht,?_⟩
  rw [sub_eq_iff_eq_add.mp k]
  ring
noncomputable abbrev TaylorWithLagrangeRemainder := @theorem_5_15

theorem theorem_5_15_bound {n : ℕ} (h : a ≠ b) (hc : ContDiffOn ℝ n f (uIcc a b))
    (hd : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a b)) (uIoo a b))
    (hb : ∀ t ∈ uIoo a b, |iteratedDerivWithin (n+1) f (uIcc a b) t| ≤ m) :
    |f b - taylorWithinEval f n (uIcc a b) a b| ≤ m / (n+1).factorial * |b-a|^(n+1) := by
  obtain ⟨t,ht,k⟩ := theorem_5_15 h hc hd
  rw [k,add_sub_cancel_left,abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (n+1).factorial : (0:ℝ) ≤ _)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hb t ht) (by positivity)) (by positivity)
noncomputable abbrev TaylorAbsoluteErrorEstimate := @theorem_5_15_bound

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
