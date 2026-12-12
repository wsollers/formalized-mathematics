import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.SmoothZeroSets
import Mathlib.Topology.MetricSpace.Contracting

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Function Real
open scoped NNReal

theorem exercise_5_22 (h : Differentiable ℝ f) (k : ∀ t, deriv f t ≠ 1)
    (hx : IsFixedPt f x) (hy : IsFixedPt f y) : x = y := by
  have P (a b : ℝ) (ha : f a = a) (hb : f b = b) (hab : a < b) : False := by
    obtain ⟨t,_,ht⟩ := theorem_5_10 (F := deriv f) hab h.continuous.continuousOn
      (fun r _ => (h r).hasDerivAt)
    rw [ha,hb] at ht
    exact k t (mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') (by simpa using ht.symm))
  exact le_antisymm (le_of_not_gt (P _ _ hy hx)) (le_of_not_gt (P _ _ hx hy))
noncomputable abbrev UniquenessWhenDerivativeAvoidsOne := @exercise_5_22

theorem exercise_5_22_b :
    let u := fun t : ℝ => t + (1+exp t)⁻¹
    ∀ t, ¬IsFixedPt u t ∧ DifferentiableAt ℝ u t ∧ 0 < deriv u t ∧ deriv u t < 1 := by
  intro u t
  have H := (hasDerivAt_id' t).add (((Real.hasDerivAt_exp t).const_add 1).inv (by positivity))
  have E : deriv u t = 1 + -exp t / (1+exp t)^2 := by simpa [u] using! H.deriv
  rw [E]
  refine ⟨ne_of_gt (lt_add_of_pos_right _ (by positivity)),H.differentiableAt,?_,?_⟩
  · field_simp
    nlinarith [exp_pos t]
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos t)) (by positivity))
noncomputable abbrev StrictDerivativeBoundWithoutFixedPoint := @exercise_5_22_b

theorem exercise_5_22_c (h : Differentiable ℝ f) (ha : a < 1)
    (H : ∀ t, |deriv f t| ≤ a) :
    ∃ x, IsFixedPt f x ∧ (∀ y, IsFixedPt f y → y = x) ∧
      ∀ y, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x) := by
  let A : ℝ≥0 := ⟨a,(abs_nonneg _).trans (H 0)⟩
  have C : ContractingWith A f := ⟨ha,lipschitzWith_of_nnnorm_deriv_le h
    (fun t => by change ‖deriv f t‖ ≤ a; simpa using H t)⟩
  exact ⟨_,C.fixedPoint_isFixedPt,fun _ hy => C.fixedPoint_unique' hy C.fixedPoint_isFixedPt,
    C.tendsto_iterate_fixedPoint⟩
noncomputable abbrev ConvergenceFromEveryStartingPoint := @exercise_5_22_c

theorem exercise_5_22_d (f : ℝ → ℝ) (x : ℝ) :
    let z := fun n : ℕ => f^[n] x
    let p := fun n => (z n,z (n+1))
    let q := fun n => (z (n+1),z (n+1))
    ∀ n, (p n).2 = f (p n).1 ∧ (p n).2 = (q n).2 ∧ (q n).1 = (q n).2 ∧
      (q n).1 = (p (n+1)).1 ∧ (p (n+1)).2 = f (q n).1 := by
  intros z p q n
  exact ⟨iterate_succ_apply' _ _ _,rfl,rfl,rfl,iterate_succ_apply' _ _ _⟩
noncomputable abbrev HorizontalAndVerticalIterationSteps := @exercise_5_22_d

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
