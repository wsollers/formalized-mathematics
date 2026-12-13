import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

/-! §7.13.8 and Note 218. Wronskians and the separation of zeros. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology Real

/-- The derivatives at any included endpoints are taken on the original domain. -/
noncomputable def exercise_7_13_8_definition (f g : ℝ → ℝ) (I : Set ℝ) (x : ℝ) : ℝ :=
  Matrix.det !![f x, g x; derivWithin f I x, derivWithin g I x]

noncomputable abbrev WronskianOn := exercise_7_13_8_definition

variable {I : Set ℝ} {f g : ℝ → ℝ} {a b : ℝ}

/-- Nonvanishing at the two ends ensures that the quotient is continuous
there, even though the assumption about `g` only concerns the interior. -/
theorem note_218 (hab : a < b) (hsub : Icc a b ⊆ I)
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    (hfa : f a = 0) (hfb : f b = 0)
    (hwa : WronskianOn f g I a ≠ 0) (hwb : WronskianOn f g I b ≠ 0)
    (hgn : ∀ x ∈ Ioo a b, g x ≠ 0) :
    ∃ x ∈ Ioo a b, HasDerivAt (f / g) 0 x ∧ WronskianOn f g I x = 0 := by
  have hclosed (x : ℝ) (hx : x ∈ Icc a b) : g x ≠ 0 := by
    rcases eq_or_lt_of_le hx.1 with h | hax
    · subst x
      intro hga
      exact hwa (by simp [WronskianOn, exercise_7_13_8_definition, hfa, hga])
    rcases eq_or_lt_of_le hx.2 with h | hxb
    · subst x
      intro hgb
      exact hwb (by simp [WronskianOn, exercise_7_13_8_definition, hfb, hgb])
    exact hgn x ⟨hax, hxb⟩
  have hc := (hf.continuousOn.mono hsub).div (hg.continuousOn.mono hsub) hclosed
  have he : (f / g) a = (f / g) b := by simp [hfa, hfb]
  have hmem (x : ℝ) (hx : x ∈ Ioo a b) : I ∈ 𝓝 x :=
    mem_of_superset (Icc_mem_nhds hx.1 hx.2) hsub
  let D := fun x => (deriv f x * g x - f x * deriv g x) / g x ^ 2
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (f / g) (D x) x :=
    (hf.differentiableAt (hmem x hx)).hasDerivAt.div
      (hg.differentiableAt (hmem x hx)).hasDerivAt (hgn x hx)
  obtain ⟨x, hx, hz⟩ := exists_hasDerivAt_eq_zero hab hc he hd
  refine ⟨x, hx, (hd x hx).congr_deriv hz, ?_⟩
  dsimp only [D] at hz
  have hnum := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (hgn x hx))
  simp only [WronskianOn, exercise_7_13_8_definition, Matrix.det_fin_two_of,
    derivWithin_of_mem_nhds (hmem x hx)]
  rw [mul_comm (g x), sub_eq_zero]
  exact (sub_eq_zero.mp hnum).symm

abbrev RolleOnQuotientForcesWronskianZero := @note_218

theorem exercise_7_13_8 (hI : I.OrdConnected)
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    (hw : ∀ x ∈ I, WronskianOn f g I x ≠ 0)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hfa : f a = 0) (hfb : f b = 0) :
    ∃ x ∈ Ioo a b, g x = 0 := by
  by_contra h
  have hsub := hI.out ha hb
  obtain ⟨x, hx, _, hz⟩ := note_218 hab hsub hf hg hfa hfb (hw a ha) (hw b hb)
    (fun t ht hgt => h ⟨t, ht, hgt⟩)
  exact hw x (hsub (Ioo_subset_Icc_self hx)) hz

abbrev NonvanishingWronskianSeparatesZeros := @exercise_7_13_8

theorem exercise_7_13_8_example :
    Differentiable ℝ Real.sin ∧ Differentiable ℝ Real.cos ∧
    (∀ x, WronskianOn Real.sin Real.cos univ x = -1) ∧
    Real.sin 0 = 0 ∧ Real.sin π = 0 ∧ π / 2 ∈ Ioo (0 : ℝ) π ∧ Real.cos (π / 2) = 0 ∧
    ∀ a b : ℝ, a < b → Real.sin a = 0 → Real.sin b = 0 → ∃ x ∈ Ioo a b, Real.cos x = 0 := by
  have hw (x : ℝ) : WronskianOn Real.sin Real.cos univ x = -1 := by
    simp only [WronskianOn, exercise_7_13_8_definition, Matrix.det_fin_two_of,
      derivWithin_univ, Real.deriv_sin, Real.deriv_cos]
    nlinarith [Real.sin_sq_add_cos_sq x]
  refine ⟨Real.differentiable_sin, Real.differentiable_cos, hw, Real.sin_zero, Real.sin_pi,
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩, Real.cos_pi_div_two, ?_⟩
  intro a b hab ha hb
  exact exercise_7_13_8 ordConnected_univ Real.differentiable_sin.differentiableOn
    Real.differentiable_cos.differentiableOn (fun x _ => by rw [hw]; exact neg_ne_zero.mpr one_ne_zero)
    (mem_univ a) (mem_univ b) hab ha hb

abbrev SineCosineWronskianAndInterlacing := exercise_7_13_8_example

end Bruckner.ElementaryRealAnalysis.Chapter07
