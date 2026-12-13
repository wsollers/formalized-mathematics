import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §7.2.2. One oscillation gives both the corners in Exercise 7.2.16
and the discontinuity of the derivative in Exercise 7.2.21. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter Real
open scoped Topology

noncomputable section

private def oscillation (x : ℝ) := x ^ 2 * sin (π / x)

private theorem oscillationZero : HasDerivAt oscillation 0 0 := by
  refine (example_7_5 (f := oscillation) (Eventually.of_forall fun y => ?_)).2
  rw [oscillation, abs_mul, abs_of_nonneg (sq_nonneg y)]
  exact mul_le_of_le_one_right (sq_nonneg y) (abs_sin_le_one _)

private theorem oscillationAway {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt oscillation (2 * x * sin (π / x) - π * cos (π / x)) x := by
  have hp := (hasDerivAt_id' x).fun_pow 2
  have hq := ((hasDerivAt_const x π).fun_div (hasDerivAt_id' x) hx).sin
  have hd := hp.fun_mul hq
  have he : (↑(2 : ℕ) * x ^ (2 - 1 : ℕ) * 1) * sin (π / x) +
      x ^ 2 * (cos (π / x) * ((0 * x - π * 1) / x ^ 2)) =
      2 * x * sin (π / x) - π * cos (π / x) := by
    norm_num
    field_simp
    <;> ring
  rw [← he]
  exact hd

private theorem oscillationEverywhere : Differentiable ℝ oscillation := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact oscillationZero.differentiableAt
  exact (oscillationAway hx).differentiableAt

private theorem reciprocalZero (n : ℕ) (hn : 0 < n) :
    oscillation (1 / (n : ℝ)) = 0 ∧ |deriv oscillation (1 / (n : ℝ))| = π := by
  have hx : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have he : π / (1 / (n : ℝ)) = n * π := by simp [div_eq_mul_inv, mul_comm]
  rw [(oscillationAway hx.ne').deriv]
  unfold oscillation
  rw [he, sin_nat_mul_pi, cos_nat_mul_pi]
  simp [abs_mul, abs_pow, abs_of_pos pi_pos]

private theorem cornerAtSimpleZero {f : ℝ → ℝ} {x : ℝ} (hz : f x = 0)
    (hd : DifferentiableAt ℝ f x) (hne : deriv f x ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y => |f y|) x := by
  intro ha
  have h₁ : IsLocalMin (fun y => |f y|) x := by
    refine Eventually.of_forall fun y => ?_
    change |f x| ≤ |f y|
    rw [hz, abs_zero]
    exact abs_nonneg _
  have h₂ : IsLocalMin (fun y => |f y| - f y) x := by
    refine Eventually.of_forall fun y => ?_
    change |f x| - f x ≤ |f y| - f y
    rw [hz, abs_zero, sub_zero]
    exact sub_nonneg.mpr (le_abs_self _)
  have h := h₂.hasDerivAt_eq_zero (ha.hasDerivAt.sub hd.hasDerivAt)
  rw [h₁.hasDerivAt_eq_zero ha.hasDerivAt, zero_sub, neg_eq_zero] at h
  exact hne h

theorem note_168_reciprocals :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧
      ∀ n : ℕ, 2 ≤ n → 1 / (n : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
        ¬ DifferentiableWithinAt ℝ f (Icc 0 1) (1 / (n : ℝ)) := by
  refine ⟨fun x => |oscillation x|, oscillationEverywhere.continuous.abs.continuousOn, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < 1 / (n : ℝ) := one_div_pos.mpr (zero_lt_one.trans hn')
  have hu : 1 / (n : ℝ) < 1 := by
    simpa using one_div_lt_one_div_of_lt zero_lt_one hn'
  obtain ⟨hz, hd⟩ := reciprocalZero n (by omega)
  have hne : deriv oscillation (1 / (n : ℝ)) ≠ 0 :=
    abs_pos.mp (by rw [hd]; exact pi_pos)
  refine ⟨⟨hp, hu⟩, fun h => ?_⟩
  exact cornerAtSimpleZero hz (oscillationEverywhere _) hne
    (h.differentiableAt (Icc_mem_nhds hp hu))

abbrev ContinuousFunctionWithCornersAtAllProperReciprocals := note_168_reciprocals

theorem exercise_7_2_16 :
    ∃ (f : ℝ → ℝ) (E : Set ℝ), ContinuousOn f (Icc 0 1) ∧ E.Infinite ∧
      E ⊆ Icc 0 1 ∧ ∀ x ∈ E, ¬ DifferentiableWithinAt ℝ f (Icc 0 1) x := by
  obtain ⟨f, hc, h⟩ := note_168_reciprocals
  let u (n : ℕ) := 1 / (↑(n + 2) : ℝ)
  have hu : StrictAnti u := by
    intro m n hmn
    unfold u
    exact one_div_lt_one_div_of_lt (by positivity) (Nat.cast_lt.mpr (by omega))
  refine ⟨f, range u, hc, infinite_range_of_injective hu.injective, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Ioo_subset_Icc_self (h (n + 2) (by omega)).1
  · rintro _ ⟨n, rfl⟩
    exact (h (n + 2) (by omega)).2

abbrev ContinuousOnUnitIntervalWithInfinitelyManyCorners := exercise_7_2_16

theorem exercise_7_2_21 :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ ¬ ContinuousAt (deriv f) 0 := by
  refine ⟨oscillation, oscillationEverywhere, ?_⟩
  intro hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc π pi_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hp : 0 < 1 / (↑(n + 1) : ℝ) := by positivity
  have hd : dist (1 / (↑(n + 1) : ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp, Nat.cast_add, Nat.cast_one]
    exact hn
  have hbad := h hd
  rw [Real.dist_eq, oscillationZero.deriv, sub_zero, (reciprocalZero _ (Nat.succ_pos n)).2] at hbad
  exact (lt_irrefl _ hbad)

abbrev EverywhereDifferentiableWithDerivativeDiscontinuousAtZero := exercise_7_2_21

end
end Bruckner.ElementaryRealAnalysis.Chapter07
