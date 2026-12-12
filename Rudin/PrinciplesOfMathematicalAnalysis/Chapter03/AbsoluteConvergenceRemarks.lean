import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannRearrangement
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesTails
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false

theorem theorem_3_54_prescribed_sum (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) (s : ℝ) :
    ∃ e : Equiv.Perm ℕ,definition_3_21 (fun n => a (e n)) s := by
  obtain ⟨e,hlo,hhi⟩ := theorem_3_54 a ha s s le_rfl
  exact ⟨e,(examples_3_18c _ s).mpr ⟨hhi,hlo⟩⟩
abbrev ConditionalRealSeriesCanBeRearrangedToAnyRealSum := @theorem_3_54_prescribed_sum

theorem remarks_3_46_rearrangements_fail (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) :
    ∃ e : Equiv.Perm ℕ,definition_3_21_diverges (fun n => a (e n)) := by
  obtain ⟨e,_,hhi⟩ := theorem_3_54 a ha ⊥ ⊤ bot_le
  refine ⟨e,?_⟩
  rintro ⟨s,hs⟩
  have hf := ((examples_3_18c _ s).mp hs).1
  rw [hhi] at hf
  exact EReal.top_ne_coe s hf
abbrev EveryConditionalRealSeriesHasADivergentRearrangement := @remarks_3_46_rearrangements_fail

theorem remarks_3_46_comparison (a : ℕ → ℂ) (c : ℕ → ℝ)
    (hc : definition_3_21_converges c) (h : ∀ᶠ n in atTop,‖a n‖ ≤ c n) : absolute_convergence a := by
  apply theorem_3_25a (fun n => ‖a n‖) c hc
  simpa only [norm_norm] using h
abbrev ComparisonConvergenceCriterionActuallyGivesAbsoluteConvergence := @remarks_3_46_comparison

theorem remarks_3_46_root (a : ℕ → ℂ) (h : definition_3_16_upper (theorem_3_33_roots a) < 1) :
    absolute_convergence a := (helper_nonnegative_series_iff _ (fun _ => norm_nonneg _)).mpr (theorem_3_33_converges a h).2
abbrev RootConvergenceCriterionActuallyGivesAbsoluteConvergence := @remarks_3_46_root

theorem remarks_3_46_ratio (a : ℕ → ℂ) (hne : ∀ᶠ n in atTop,a n ≠ 0)
    (h : definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1) : absolute_convergence a :=
  (helper_nonnegative_series_iff _ (fun _ => norm_nonneg _)).mpr (theorem_3_34_converges a hne h).2
abbrev RatioConvergenceCriterionActuallyGivesAbsoluteConvergence := @remarks_3_46_ratio

theorem remarks_3_46_power (a : ℕ → ℂ) (z : ℂ) (h : (‖z‖:EReal) < theorem_3_39_radius a) :
    absolute_convergence (definition_3_38 a z) :=
  (helper_nonnegative_series_iff _ (fun _ => norm_nonneg _)).mpr (theorem_3_39_inside a z h).2
abbrev InteriorPowerSeriesConvergenceIsAbsolute := @remarks_3_46_power

theorem remarks_3_46 (a b : ℕ → ℂ) (c : ℕ → ℝ) (z A B : ℂ) :
    (∀ u : ℕ → ℝ,(∀ n,0 ≤ u n) → (absolute_convergence u ↔ definition_3_21_converges u)) ∧
    remarks_3_46_conditional (fun n : ℕ => (-1:ℝ)^n/(n+1)) ∧
    (definition_3_21_converges c → (∀ᶠ n in atTop,‖a n‖ ≤ c n) → absolute_convergence a) ∧
    (definition_3_16_upper (theorem_3_33_roots a) < 1 → absolute_convergence a) ∧
    ((∀ᶠ n in atTop,a n ≠ 0) → definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1 → absolute_convergence a) ∧
    ((‖z‖:EReal) < theorem_3_39_radius a → absolute_convergence (definition_3_38 a z)) ∧
    (absolute_convergence a → absolute_convergence b → definition_3_21 a A → definition_3_21 b B →
      absolute_convergence (definition_3_48 a b) ∧ definition_3_21 (definition_3_48 a b) (A*B)) ∧
    (absolute_convergence a → definition_3_21 a A → ∀ e : Equiv.Perm ℕ,
      absolute_convergence (definition_3_52 a e) ∧ definition_3_21 (definition_3_52 a e) A) ∧
    (∃ u : ℕ → ℝ,remarks_3_46_conditional u ∧ definition_3_21_diverges
      (fun n => ∑ k ∈ Finset.range (n+1),u k*u (n-k))) ∧
    (∀ u : ℕ → ℝ,remarks_3_46_conditional u → ∃ e : Equiv.Perm ℕ,definition_3_21_diverges (fun n => u (e n))) := by
  refine ⟨remarks_3_46_positive,remarks_3_46_alternating_harmonic,
    remarks_3_46_comparison a c,remarks_3_46_root a,remarks_3_46_ratio a,
    remarks_3_46_power a z,?_,?_,⟨example_3_49_terms,example_3_49⟩,remarks_3_46_rearrangements_fail⟩
  · intro ha hb hA hB
    exact ⟨exercise_3_13 a b ha hb,theorem_3_50 a b A B hA hB ha⟩
  · intro ha hA e
    exact theorem_3_55 a A ha hA e
abbrev ConditionalConvergenceAndAbsoluteTests := @remarks_3_46
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
