import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesLines
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Chapter04

theorem partials_9_16_examples (n : ℕ) (hn : n ≤ 1) :
    (¬ ContinuousAt (exercise_4_7 n) (0,0)) ∧
    ∀ x y : ℝ, DifferentiableAt ℝ (fun t => exercise_4_7 n (t,y)) x ∧
      DifferentiableAt ℝ (fun t => exercise_4_7 n (x,t)) y := by
  constructor
  · interval_cases n
    · exact exercise_4_7_discontinuous
    intro h
    obtain ⟨p, hp, q⟩ := exercise_4_7_unbounded _ (h.preimage_mem_nhds
      (Iio_mem_nhds (show exercise_4_7 1 (0,0) < 1 by simp [exercise_4_7]))) 1
    exact (not_lt.mpr q.le) hp
  intro x y
  constructor
  · by_cases h : y = 0
    · simp [h, exercise_4_7]
    have p : x ^ 2 + y ^ (4 + 2*n) ≠ 0 := by
      interval_cases n <;> norm_num <;> positivity
    unfold exercise_4_7
    fun_prop
  · by_cases h : x = 0
    · simp [h, exercise_4_7]
    have p : x ^ 2 + y ^ (4 + 2*n) ≠ 0 := by
      interval_cases n <;> norm_num <;> positivity
    unfold exercise_4_7
    fun_prop
noncomputable abbrev PartialExamples := @partials_9_16_examples

theorem partials_9_16_continuous :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
    DifferentiableAt ℝ (fun x => f (x,0)) 0 ∧ DifferentiableAt ℝ (fun y => f (0,y)) 0 ∧
    ¬DifferentiableAt ℝ f (0,0) := by
  let f := fun p : ℝ × ℝ => min |p.1| |p.2|
  refine ⟨f, by unfold f; fun_prop, ?_, ?_, ?_⟩
  · simp [f]
  · simp [f]
  · intro h
    have d : DifferentiableAt ℝ (fun t : ℝ => (t,t)) 0 := by fun_prop
    change DifferentiableAt ℝ f ((fun t : ℝ => (t,t)) 0) at h
    exact not_differentiableAt_abs_zero (by simpa [Function.comp_def, f] using h.comp (f := fun t : ℝ => (t,t)) 0 d)
noncomputable abbrev ContinuousPartialCounterexample := @partials_9_16_continuous

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
