import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §2.14, problems 7–10 (PDF 118). A real quotient must have a nonzero denominator. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter
open scoped Topology

theorem exercise_2_14_7 (s : ℕ → ℝ) (α : ℝ) (hd : ∀ᶠ n in atTop, s n + α ≠ 0)
    (h : Tendsto (fun n => (s n - α) / (s n + α)) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 α) := by
  let r := fun n => (s n - α) / (s n + α)
  have h₁ : Tendsto (fun n => 1 - r n) atTop (𝓝 1) := by
    simpa only [sub_zero] using h.const_sub 1
  have h₂ : Tendsto (fun n => α * (1 + r n)) atTop (𝓝 α) := by
    simpa only [add_zero, mul_one] using (h.const_add 1).const_mul α
  have h₃ := h₂.div h₁ one_ne_zero
  rw [div_one] at h₃
  refine h₃.congr' ?_
  filter_upwards [hd, h₁.eventually_ne one_ne_zero] with n hn hr
  apply (div_eq_iff hr).mpr
  have he : r n * (s n + α) = s n - α := div_mul_cancel₀ _ hn
  linarith

abbrev VanishingRelativeDifference := exercise_2_14_7

theorem exercise_2_14_8 (x : ℝ) :
    Tendsto (fun n : ℕ => ((1 - x ^ 2) / (1 + x ^ 2)) ^ (n + 1))
      atTop (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases hx : x = 0
  · simp [hx, tendsto_const_nhds]
  rw [if_neg hx]
  apply (tendsto_add_atTop_iff_nat (f := fun n => ((1 - x ^ 2) / (1 + x ^ 2)) ^ n) 1).mpr
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  rw [abs_div, abs_of_pos (show 0 < 1 + x ^ 2 by positivity), div_lt_one (by positivity), abs_lt]
  constructor <;> nlinarith [sq_pos_of_ne_zero hx]

abbrev RationalPowerLimitOnRealLine := exercise_2_14_8

private theorem smallReciprocalPower (z : ℝ) (hz : z ≠ 0) (hb : |z| < 1) :
    Tendsto (fun n : ℕ => 1 / (z ^ n + (z ^ n)⁻¹)) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb
  have hl := ht.div ((ht.pow 2).add_const 1) (by norm_num)
  rw [zero_div] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hp := pow_ne_zero n hz
  have he : z ^ n + (z ^ n)⁻¹ = ((z ^ n) ^ 2 + 1) / z ^ n := by
    field_simp
    <;> ring
  rw [he, div_div_eq_mul_div, one_mul]

theorem exercise_2_14_9 (x : ℝ) :
    (x ≠ 0 ∧ (∀ n : ℕ, x ^ (n + 1) + (x ^ (n + 1))⁻¹ ≠ 0) ∧
      ∃ L, Tendsto (fun n : ℕ => 1 / (x ^ (n + 1) + (x ^ (n + 1))⁻¹))
      atTop (𝓝 L)) ↔ x ≠ 0 ∧ x ≠ -1 := by
  constructor
  · rintro ⟨hx, -, L, h⟩
    refine ⟨hx, ?_⟩
    rintro rfl
    have ha : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 (2 * L)) := by
      apply (tendsto_add_atTop_iff_nat 1).mp
      refine (h.const_mul 2).congr' (Eventually.of_forall fun n => ?_)
      rw [← inv_pow, inv_neg, inv_one, ← two_mul, one_div, mul_inv_rev, ← inv_pow,
        inv_neg, inv_one]
      ring
    have hb : Tendsto (fun n : ℕ => -((-1 : ℝ) ^ n)) atTop (𝓝 (2 * L)) := by
      simpa only [Function.comp_def, pow_succ, mul_neg_one] using ha.comp (tendsto_add_atTop_nat 1)
    have hc := tendsto_nhds_unique hb ha.neg
    have he : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 |2 * L|) := by
      simpa [abs_pow] using ha.abs
    have hf := tendsto_const_nhds_iff.mp he
    rw [show 2 * L = 0 by linarith, abs_zero] at hf
    norm_num at hf
  · rintro ⟨hx, hm⟩
    have hd (n : ℕ) : x ^ (n + 1) + (x ^ (n + 1))⁻¹ ≠ 0 := by
      intro he
      have hp := congrArg (fun t => t * x ^ (n + 1)) he
      simp only [add_mul, inv_mul_cancel₀ (pow_ne_zero _ hx), zero_mul] at hp
      nlinarith [sq_nonneg (x ^ (n + 1))]
    refine ⟨hx, hd, ?_⟩
    by_cases he : x = 1
    · exact ⟨1 / 2, by simp [he, tendsto_const_nhds, one_add_one_eq_two]⟩
    refine ⟨0, ?_⟩
    rcases lt_trichotomy |x| 1 with hb | hb | hb
    · exact (smallReciprocalPower x hx hb).comp (tendsto_add_atTop_nat 1)
    · rcases le_total 0 x with hp | hp
      · exact (he ((abs_of_nonneg hp).symm.trans hb)).elim
      · rw [abs_of_nonpos hp] at hb
        exact (hm (by linarith)).elim
    · have hinv : |x⁻¹| < 1 := by
        rw [abs_inv, inv_lt_one₀ (abs_pos.mpr hx)]
        exact hb
      have h := (smallReciprocalPower x⁻¹ (inv_ne_zero hx) hinv).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, inv_pow, inv_inv, add_comm] using h

abbrev ReciprocalSymmetricPowersDomain := exercise_2_14_9

theorem exercise_2_14_10 (f : ℝ → ℝ) (hp : ∀ t, 0 < f t)
    (hf : ∀ t, DifferentiableAt ℝ f t) (hc : Continuous (deriv f))
    (hn : ∀ t, deriv f t < 0) (θ : ℝ) :
    Tendsto (fun n : ℕ => (fun t => t - f t / deriv f t)^[n] θ) atTop atTop := by
  let x := fun n : ℕ => (fun t => t - f t / deriv f t)^[n] θ
  have hstep (n : ℕ) : x (n + 1) = x n - f (x n) / deriv f (x n) :=
    Function.iterate_succ_apply' _ n θ
  have hm : Monotone x := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep]
    linarith [div_neg_of_pos_of_neg (hp (x n)) (hn (x n))]
  rcases tendsto_atTop_of_monotone hm with ht | ⟨L, hL⟩
  · exact ht
  have hq := ((hf L).continuousAt.tendsto.comp hL).div (hc.continuousAt.tendsto.comp hL)
    (hn L).ne
  have ht : Tendsto (fun n => x (n + 1)) atTop (𝓝 (L - f L / deriv f L)) :=
    (hL.sub hq).congr' (Eventually.of_forall fun n => (hstep n).symm)
  have he := tendsto_nhds_unique ht (hL.comp (tendsto_add_atTop_nat 1))
  linarith [div_neg_of_pos_of_neg (hp L) (hn L)]

abbrev NewtonEscapesForPositiveDecreasingFunction := exercise_2_14_10

end Bruckner.ElementaryRealAnalysis.Chapter02
