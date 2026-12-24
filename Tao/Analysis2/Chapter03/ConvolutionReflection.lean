import Tao.Analysis2.Chapter03.ConvolutionContinuity

/-! Proposition 3.8.11(b) and Exercise 3.8.4(b), PDF 74, 78.
Reflect the subdivision by y ↦ x − y. The cells occur in reverse order
but their lengths and the areas of the steps are unchanged. -/

namespace Tao.Analysis2.Chapter03

open Set

variable {a b A B : ℝ} {f g : ℝ → ℝ}

lemma StepArea.reflect (step : StepArea f a b A) (x : ℝ) :
    StepArea (fun z => f (x-z)) (x-b) (x-a) A := by
  induction step with
  | @constant a b c ordered value =>
    rw [show b-a = (x-a) - (x-b) by ring]
    apply StepArea.constant (sub_le_sub_left ordered x)
    exact fun z hz => value (x-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  | join _ _ first second =>
    rw [add_comm]
    exact second.join first

lemma RiemannArea.reflectedValue (x : ℝ)
    (first : RiemannArea f a b A) (second : RiemannArea g (x-b) (x-a) B)
    (same : ∀ y, g y = f (x-y)) : A = B := by
  apply le_antisymm
  · apply first.lower.2
    rintro s ⟨u, step, below⟩
    apply second.lower.1
    refine ⟨_, step.reflect x, fun z hz => ?_⟩
    rw [same z]
    exact below (x-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  · apply second.lower.2
    rintro s ⟨u, step, below⟩
    have reflected : StepArea (fun z => u (x-z)) a b s := by
      simpa only [sub_sub_cancel] using step.reflect x
    apply first.lower.1
    refine ⟨_, reflected, fun z hz => ?_⟩
    have bound := below (x-z) ⟨sub_le_sub_left hz.2 x, sub_le_sub_left hz.1 x⟩
    simpa only [same, sub_sub_cancel] using bound

theorem proposition_3_8_11_b (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    DarbouxConvolution f g = DarbouxConvolution g f := by
  obtain ⟨a,b,proper,first⟩ := enlargeToProperInterval hs
  obtain ⟨c,d,second⟩ := ht
  funext x
  have area := convolutionAreaOn hf hg first x
  obtain ⟨continuous, _, value⟩ := p073_l43 hg hf second x
  have support : SupportedOn (x-b) (x-a) (integrand g f x) := by
    intro y outside
    have away : x-y ∉ Icc a b := fun h => outside ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [integrand, first _ away, mul_zero]
  have other := (compactAreaOn continuous support).mp value
  rw [ClosedIntervalArea, if_pos proper.le] at area
  rw [ClosedIntervalArea, if_pos (sub_le_sub_left proper.le x)] at other
  exact RiemannArea.reflectedValue x area other fun y => by simp [integrand, mul_comm]

abbrev ConvolutionCommutative := @proposition_3_8_11_b
abbrev exercise_3_8_4_b := @proposition_3_8_11_b
abbrev VerifyConvolutionCommutativity := @exercise_3_8_4_b

end Tao.Analysis2.Chapter03
