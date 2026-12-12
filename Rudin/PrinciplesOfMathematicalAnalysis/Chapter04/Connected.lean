import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Noncompact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open Real

theorem example_4_21 :
    Continuous Circle.exp ∧ BijOn Circle.exp (Ico 0 (2 * π)) univ ∧
    ¬IsCompact (Ico 0 (2 * π)) ∧ IsCompact (univ : Set Circle) := by
  refine ⟨Circle.exp.continuous, ⟨mapsTo_univ _ _, Circle.exp_injOn_Ico (by simp), ?_⟩,
    mt isCompact_Ico_iff.mp two_pi_pos.not_ge, isCompact_univ⟩
  intro z _
  obtain ⟨x, hx, hz⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
  rcases le_or_gt 0 x with h | h
  · exact ⟨x, ⟨h, by linarith [hx.2, pi_pos]⟩, hz⟩
  exact ⟨x + 2 * π, ⟨by linarith [hx.1, pi_pos], by linarith⟩,
    (Circle.exp_add_two_pi x).trans hz⟩
abbrev HalfOpenCircleParametrization := @example_4_21

theorem example_4_21_coordinates (x : ℝ) :
    (Circle.exp x : ℂ).re = Real.cos x ∧ (Circle.exp x : ℂ).im = Real.sin x := by
  rw [Circle.coe_exp]
  exact ⟨Complex.exp_ofReal_mul_I_re x, Complex.exp_ofReal_mul_I_im x⟩
abbrev CircleCosineAndSineCoordinates := @example_4_21_coordinates

theorem example_4_21_inverse (g : Circle → ℝ)
    (hg : ∀ x ∈ Ico 0 (2 * π), g (Circle.exp x) = x) : ¬ContinuousAt g 1 := by
  intro hc
  have h0 := hg 0 ⟨le_rfl, two_pi_pos⟩
  rw [Circle.exp_zero] at h0
  have h : Tendsto Circle.exp (𝓝[<] (2 * π)) (𝓝 1) := by
    simpa only [Circle.exp_two_pi] using
      (Circle.exp.continuous.tendsto (2 * π)).mono_left nhdsWithin_le_nhds
  have h' : Tendsto (g ∘ Circle.exp) (𝓝[<] (2 * π)) (𝓝 (2 * π)) := by
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds two_pi_pos)]
      with x hx hx'
    exact (hg x ⟨le_of_lt hx', hx⟩).symm
  exact two_pi_pos.ne (h0.symm.trans (tendsto_nhds_unique (hc.tendsto.comp h) h'))
abbrev CircleInverseDiscontinuousAtOne := @example_4_21_inverse

theorem theorem_4_22 {E : Set X} {f : X → Y} (he : IsPreconnected E)
    (hf : ContinuousOn f E) : IsPreconnected (f '' E) := he.image f hf
abbrev ConnectedContinuousImage := @theorem_4_22

theorem theorem_4_23 {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Ioo (f a) (f b) ⊆ f '' Ioo a b ∧ Ioo (f b) (f a) ⊆ f '' Ioo a b :=
  ⟨intermediate_value_Ioo hab hf, intermediate_value_Ioo' hab hf⟩
abbrev StrictIntermediateValues := @theorem_4_23

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
