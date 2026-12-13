import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityInteriorExercises
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! §5.5. The domains in a composition need not be open. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set

variable {A B : Set ℝ} {x : ℝ} {f g : ℝ → ℝ}

theorem p342_l06 (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    ContinuousOn (f - g) A := by
  exact hf.sub hg

abbrev SubtractionPreservesContinuityOnSets := @p342_l06

theorem theorem_5_40 (hx : x ∈ A) (hf : ContinuousWithinAt f A x)
    (hg : ContinuousWithinAt g A x) (c : ℝ) :
    ContinuousWithinAt (fun y => c * f y) A x ∧ ContinuousWithinAt (f + g) A x ∧
      ContinuousWithinAt (f * g) A x ∧ (g x ≠ 0 → ContinuousWithinAt (f / g) A x) := by
  exact ⟨continuousWithinAt_const.mul hf, hf.add hg, hf.mul hg, hf.div hg⟩

abbrev AlgebraOfRelativeContinuity := @theorem_5_40

theorem corollary_5_41 (p : Polynomial ℝ) : Continuous fun x => p.eval x := by
  exact p.continuous

abbrev RealPolynomialContinuity := corollary_5_41

theorem corollary_5_42 (p q : Polynomial ℝ) :
    ContinuousOn (fun x => p.eval x / q.eval x) {x | q.eval x ≠ 0} := by
  intro x hx
  exact p.continuousWithinAt.div q.continuousWithinAt hx

abbrev RationalFunctionContinuityOnDomain := corollary_5_42

theorem theorem_5_43 (hx : x ∈ A) (h : MapsTo f A B) (hf : ContinuousWithinAt f A x)
    (hg : ContinuousWithinAt g B (f x)) : ContinuousWithinAt (g ∘ f) A x := by
  exact hg.comp hf h

abbrev RelativeContinuityOfComposition := @theorem_5_43

theorem corollary_5_44 (h : MapsTo f A B) (hf : ContinuousOn f A) (hg : ContinuousOn g B) :
    ContinuousOn (g ∘ f) A := by
  exact hg.comp hf h

abbrev ContinuityOfCompositionOnDomain := @corollary_5_44

theorem exercise_5_5_1 :
    ∃ f g : ℝ → ℝ, Continuous (f + g) ∧ ¬ Continuous f ∧ ¬ Continuous g := by
  obtain ⟨f, _, _, _, hd⟩ := exercise_5_4_12_c
  refine ⟨f, -f, ?_, fun h => hd h.continuousAt, ?_⟩
  · rw [add_neg_cancel]
    exact continuous_const
  · intro h
    have hf : Continuous f := by simpa only [Pi.neg_apply, neg_neg] using h.neg
    exact hd hf.continuousAt

abbrev ContinuousSumOfTwoDiscontinuousFunctions := exercise_5_5_1

theorem exercise_5_5_2 :
    ∃ g : ℝ → ℝ, Continuous (fun x => |g x|) ∧ ¬ Continuous g := by
  obtain ⟨f, he, _, _, hd⟩ := exercise_5_4_12_c
  let g (x : ℝ) := 1 - 2 * f x
  refine ⟨g, ?_, ?_⟩
  · have h : (fun x => |g x|) = fun _ => (1 : ℝ) := by
      funext x
      by_cases hx : x = 0 <;> norm_num [g, he, hx]
    rw [h]
    exact continuous_const
  · intro hg
    have h : f = fun x => (1 - g x) / 2 := by
      funext x
      dsimp [g]
      ring
    apply hd
    rw [h]
    exact (continuousAt_const.sub hg.continuousAt).div_const _

abbrev ContinuousMagnitudeWithDiscontinuousSign := exercise_5_5_2

theorem exercise_5_5_3 (h : Continuous fun x => Real.exp (f x)) : Continuous f := by
  simpa only [Real.log_exp] using h.log (fun x => (Real.exp_pos (f x)).ne')

abbrev ExponentialReflectsContinuity := @exercise_5_5_3

theorem exercise_5_5_4 : ∃ g : ℝ → ℝ, Continuous (g ∘ g) ∧ ¬ Continuous g := by
  obtain ⟨f, he, _, _, hd⟩ := exercise_5_4_12_c
  let g (x : ℝ) := 2 - f x
  have hn (x : ℝ) : g x ≠ 0 := by
    by_cases hx : x = 0 <;> norm_num [g, he, hx]
  refine ⟨g, ?_, ?_⟩
  · have h : g ∘ g = fun _ => (2 : ℝ) := by
      funext x
      change 2 - f (g x) = 2
      rw [he, if_neg (hn x), sub_zero]
    rw [h]
    exact continuous_const
  · intro hg
    have h : f = fun x => 2 - g x := by
      funext x
      exact (sub_sub_cancel 2 (f x)).symm
    apply hd
    rw [h]
    exact continuousAt_const.sub hg.continuousAt

abbrev ContinuousSecondIterateOfDiscontinuousFunction := exercise_5_5_4

end Bruckner.ElementaryRealAnalysis.Chapter05
