import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.NewtonConvergence
import Mathlib.Analysis.ODE.Gronwall

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exercise_5_26 {u v : ℝ → V} (h : ∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t)
    (z : u a = 0) (B : ∀ t ∈ Icc a b, ‖v t‖ ≤ m*‖u t‖) :
    ∀ t ∈ Icc a b, u t = 0 := by
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := v)
    (δ := 0) (K := m) (ε := 0) (a := a) (b := b)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by simp [z]) (fun t ht => by simpa using B t (Ico_subset_Icc_self ht))
  intro t ht
  simpa [gronwallBound_ε0] using H t ht
noncomputable abbrev VanishingUnderDerivativeGrowthBound := @exercise_5_26

def exercise_5_27_solution (φ : ℝ → ℝ → ℝ) (a b α β c : ℝ) (f : ℝ → ℝ) : Prop :=
  f a = c ∧ MapsTo f (Icc a b) (Icc α β) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt f (φ t (f t)) (Icc a b) t
noncomputable abbrev RectangularInitialValueSolution := @exercise_5_27_solution

theorem exercise_5_27 {φ : ℝ → ℝ → ℝ} {α β c : ℝ}
    (H : ∀ t ∈ Icc a b, ∀ y ∈ Icc α β, ∀ z ∈ Icc α β, |φ t y-φ t z| ≤ m*|y-z|)
    (h : exercise_5_27_solution φ a b α β c f) (k : exercise_5_27_solution φ a b α β c g) :
    EqOn f g (Icc a b) := by
  have E := exercise_5_26 (u := fun t => f t - g t) (v := fun t => φ t (f t)-φ t (g t))
    (a := a) (b := b) (m := m) (fun t ht => (h.2.2 t ht).sub (k.2.2 t ht))
    (by simp [h.1,k.1]) (fun t ht => by simpa using H t ht _ (h.2.1 ht) _ (k.2.1 ht))
  exact fun t ht => sub_eq_zero.mp (E t ht)
noncomputable abbrev ScalarInitialValueUniqueness := @exercise_5_27

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
