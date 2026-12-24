import Tao.Analysis2.Chapter03.ConvolutionReflection
import Tao.Analysis2.Chapter03.PolynomialApproximationIdentity
import Tao.Analysis2.Chapter03.TermwiseIntegration

/-! Proposition 3.8.11(c), Exercises 3.8.4(c) and 3.8.5, PDF 74 and 78.
Use the same supporting interval for every integral. A negative scalar
interchanges lower and upper steps. -/

namespace Tao.Analysis2.Chapter03

open Set

variable {a b A B : ℝ} {f g h : ℝ → ℝ}

lemma RiemannArea.sameValue (first : RiemannArea f a b A) (second : RiemannArea g a b B)
    (agree : EqOn f g (Icc a b)) : A = B := by
  have equal := second.positiveScaleValue first zero_lt_one
    (by simpa only [one_mul] using agree)
  exact equal.trans (one_mul B)

lemma ClosedIntervalArea.sameValue (first : ClosedIntervalArea f a b A)
    (second : ClosedIntervalArea g a b B) (agree : EqOn f g (Icc a b)) : A = B := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at first second
    exact first.sameValue second agree
  · simp only [ClosedIntervalArea, if_neg ordered] at first second
    exact first.trans second.symm

lemma RiemannArea.scaleValue (original : RiemannArea f a b A) (scaled : RiemannArea g a b B)
    (r : ℝ) (agree : EqOn g (fun x => r * f x) (Icc a b)) : B = r * A := by
  rcases lt_trichotomy r 0 with negative | zero | positive
  · rw [mul_comm]
    apply le_antisymm
    · apply (le_div_iff_of_neg negative).mp
      apply original.lower.2
      rintro s ⟨u, step, below⟩
      apply (le_div_iff_of_neg negative).mpr
      rw [mul_comm]
      apply scaled.upper.1
      exact ⟨_, step.scale r, fun x hx =>
        (agree hx).trans_le (mul_le_mul_of_nonpos_left (below x hx) negative.le)⟩
    · apply (div_le_iff_of_neg negative).mp
      apply original.upper.2
      rintro t ⟨u, step, above⟩
      apply (div_le_iff_of_neg negative).mpr
      rw [mul_comm]
      apply scaled.lower.1
      exact ⟨_, step.scale r, fun x hx =>
        (mul_le_mul_of_nonpos_left (above x hx) negative.le).trans_eq (agree hx).symm⟩
  · subst r
    rw [zero_mul]
    exact scaled.sameValue (RiemannArea.zero original.ordered) (by simpa only [zero_mul] using agree)
  · exact original.positiveScaleValue scaled positive agree

lemma ClosedIntervalArea.scaleValue (original : ClosedIntervalArea f a b A)
    (scaled : ClosedIntervalArea g a b B) (r : ℝ)
    (agree : EqOn g (fun x => r * f x) (Icc a b)) : B = r * A := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at original scaled
    exact original.scaleValue scaled r agree
  · simp only [ClosedIntervalArea, if_neg ordered] at original scaled
    rw [original, scaled, mul_zero]

lemma RiemannArea.scaleContinuous (area : RiemannArea f a b A)
    (continuous : ContinuousOn f (Icc a b)) (r : ℝ) :
    RiemannArea (fun t => r * f t) a b (r * A) := by
  have scaled : ContinuousOn (fun t => r * f t) (Icc a b) := continuousOn_const.mul continuous
  obtain ⟨B, value⟩ := continuousIntervalArea scaled
  rw [ClosedIntervalArea, if_pos area.ordered] at value
  rw [← area.scaleValue value r (fun _ _ => rfl)]
  exact value

theorem proposition_3_8_11_c (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hs : CompactlySupported f) (r : ℝ) :
    DarbouxConvolution f (g+h) = DarbouxConvolution f g + DarbouxConvolution f h ∧
    DarbouxConvolution f (fun x => r*g x) = DarbouxConvolution (fun x => r*f x) g ∧
    DarbouxConvolution (fun x => r*f x) g = fun x => r * DarbouxConvolution f g x := by
  obtain ⟨a,b,support⟩ := hs
  have scaledSupport : SupportedOn a b (fun x => r*f x) := fun x hx => by simp [support x hx]
  have scaled (x) := convolutionAreaOn (continuous_const.mul hf) hg scaledSupport x
  refine ⟨?_, ?_, ?_⟩ <;> funext x
  · apply (convolutionAreaOn hf (hg.add hh) support x).sameValue
      ((convolutionAreaOn hf hg support x).add (convolutionAreaOn hf hh support x))
    intro y _
    simp [integrand, mul_add]
  · apply (convolutionAreaOn hf (continuous_const.mul hg) support x).sameValue (scaled x)
    intro y _
    simp only [integrand, Pi.mul_apply]
    ring
  · apply (convolutionAreaOn hf hg support x).scaleValue (scaled x) r
    intro y _
    simp [integrand, mul_assoc]

abbrev ConvolutionLinear := @proposition_3_8_11_c
abbrev exercise_3_8_4_c := @proposition_3_8_11_c
abbrev VerifyConvolutionLinearity := @exercise_3_8_4_c

theorem exercise_3_8_5 {c : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : SupportedOn 0 1 f) (hc : ∀ x ∈ Icc 0 2, g x = c) :
    ∃ t, ∀ x ∈ Icc 1 2, DarbouxConvolution f g x = t := by
  obtain ⟨A, area⟩ := continuousIntervalArea (hf.continuousOn (s := Icc 0 1))
  refine ⟨c*A, fun x hx => ?_⟩
  apply area.scaleValue (convolutionAreaOn hf hg hs x) c
  intro y hy
  have inside : x-y ∈ Icc (0 : ℝ) 2 :=
    ⟨sub_nonneg.mpr (hy.2.trans hx.1), (sub_le_self x hy.1).trans hx.2⟩
  rw [integrand, hc (x-y) inside, mul_comm]

abbrev ConstantConvolutionOnOverlap := @exercise_3_8_5

end Tao.Analysis2.Chapter03
