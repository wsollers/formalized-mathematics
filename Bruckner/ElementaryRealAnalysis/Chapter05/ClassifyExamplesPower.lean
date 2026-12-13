import Bruckner.ElementaryRealAnalysis.Chapter02.LimitExamples
import Bruckner.ElementaryRealAnalysis.Chapter05.Discontinuities

/-! §5.9.1. Exercise 5.9.9. The sequence starts with exponent one.
The formula below represents the limit only on the complement of `{-1}`;
totalized division must not assign a domain to the odd terms there. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

noncomputable section

def exercise_5_9_9_f (x : ℝ) : ℝ :=
  if |x| < 1 then 0 else if 1 < |x| then 1 else 1 / 2

abbrev PowerRatioValue := exercise_5_9_9_f

private theorem unitAbsOnDomain {x : ℝ} (hx : x ≠ -1) (he : |x| = 1) : x = 1 := by
  rcases le_total 0 x with h | h
  · rwa [abs_of_nonneg h] at he
  · rw [abs_of_nonpos h] at he
    exact (hx (by linarith)).elim

private theorem ratioDenominator {x : ℝ} (hx : x ≠ -1) (n : ℕ) : 1 + x ^ (n + 1) ≠ 0 := by
  intro h
  have hp : |x| ^ (n + 1) = 1 := by
    rw [← abs_pow, show x ^ (n + 1) = -1 by linarith, abs_neg, abs_one]
  rcases lt_trichotomy |x| 1 with hlt | he | hgt
  · exact (pow_lt_one₀ (abs_nonneg _) hlt (Nat.succ_ne_zero n)).ne hp
  · rw [unitAbsOnDomain hx he, one_pow] at h
    norm_num at h
  · exact (one_lt_pow₀ hgt (Nat.succ_ne_zero n)).ne' hp

private theorem ratioLimit {x : ℝ} (hx : x ≠ -1) :
    Tendsto (fun n : ℕ => x ^ (n + 1) / (1 + x ^ (n + 1))) atTop (𝓝 (PowerRatioValue x)) := by
  rcases lt_trichotomy |x| 1 with hlt | he | hgt
  · have ht := Chapter02.p096_l42 x hlt
    have h := ht.div (ht.const_add 1) (by norm_num)
    rw [PowerRatioValue, exercise_5_9_9_f, if_pos hlt]
    rw [zero_div] at h
    exact h
  · rw [unitAbsOnDomain hx he]
    simpa [PowerRatioValue, exercise_5_9_9_f, one_add_one_eq_two] using
      (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1 / 2 : ℝ)))
  · have hn : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hgt)
    have hi : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hgt
    have ht := Chapter02.p096_l42 x⁻¹ hi
    have h : Tendsto (fun n : ℕ => 1 / ((x⁻¹) ^ (n + 1) + 1)) atTop (𝓝 (1 / (0 + 1) : ℝ)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div (ht.add_const 1) (by norm_num)
    rw [zero_add, div_one] at h
    rw [PowerRatioValue, exercise_5_9_9_f, if_neg hgt.not_gt, if_pos hgt]
    refine h.congr ?_
    intro n
    have hp := pow_ne_zero (n + 1) hn
    rw [← div_div_div_cancel_right₀ hp (x ^ (n + 1)) (1 + x ^ (n + 1)), add_div,
      div_self hp, one_div (x ^ (n + 1)), inv_pow]

private theorem ratioJump : HasSignedJump ({-1} : Set ℝ)ᶜ PowerRatioValue 1 1 := by
  have hm : ({-1} : Set ℝ)ᶜ ∈ 𝓝 (1 : ℝ) := compl_singleton_mem_nhds (by norm_num)
  have hr : ({-1} : Set ℝ)ᶜ ∈ 𝓝[>] 1 := mem_nhdsWithin_of_mem_nhds hm
  have hl : ({-1} : Set ℝ)ᶜ ∈ 𝓝[<] 1 := mem_nhdsWithin_of_mem_nhds hm
  unfold HasSignedJump exercise_5_1_27_jump
  rw [nhdsWithin_inter_of_mem hr, nhdsWithin_inter_of_mem hl]
  refine ⟨inferInstance, inferInstance, 1, 0, ?_, ?_, one_ne_zero, sub_zero 1⟩
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    have h : 1 < |y| := (mem_Ioi.mp hy).trans_le (le_abs_self _)
    rw [PowerRatioValue, exercise_5_9_9_f, if_neg h.not_gt, if_pos h]
  · refine tendsto_const_nhds.congr' ?_
    have hp : ∀ᶠ y in 𝓝[<] (1 : ℝ), 0 < y :=
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hp] with y hy hy'
    have h : |y| < 1 := by rw [abs_of_pos hy']; exact hy
    exact (if_pos h).symm

private theorem ratioContinuous {x : ℝ} (hx : x ≠ -1) (hn : x ≠ 1) :
    ContinuousAt PowerRatioValue x := by
  have hid : Tendsto (fun y : ℝ => y) (𝓝 x) (𝓝 x) := tendsto_id
  rw [ContinuousAt]
  apply tendsto_const_nhds.congr'
  rcases lt_trichotomy |x| 1 with hlt | he | hgt
  · filter_upwards [hid.abs.eventually (eventually_lt_nhds hlt)] with y hy
    simp only [PowerRatioValue, exercise_5_9_9_f, if_pos hlt, if_pos hy]
  · exact (hn (unitAbsOnDomain hx he)).elim
  · filter_upwards [hid.abs.eventually (eventually_gt_nhds hgt)] with y hy
    simp only [PowerRatioValue, exercise_5_9_9_f, if_neg hgt.not_gt, if_neg hy.not_gt,
      if_pos hgt, if_pos hy]

theorem exercise_5_9_9 :
    (∀ n : ℕ, 1 + (-1 : ℝ) ^ (2 * n + 1) = 0) ∧
    (∀ x L : ℝ, ((∀ n : ℕ, 1 + x ^ (n + 1) ≠ 0) ∧
      Tendsto (fun n : ℕ => x ^ (n + 1) / (1 + x ^ (n + 1))) atTop (𝓝 L)) ↔
      x ∈ ({-1} : Set ℝ)ᶜ ∧ L = PowerRatioValue x) ∧
    HasSignedJump ({-1} : Set ℝ)ᶜ PowerRatioValue 1 1 ∧
    ∀ x ∈ ({-1} : Set ℝ)ᶜ, ContinuousWithinAt PowerRatioValue ({-1} : Set ℝ)ᶜ x ↔ x ≠ 1 := by
  refine ⟨?_, ?_, ratioJump, ?_⟩
  · intro n
    rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, add_neg_cancel]
  · intro x L
    constructor
    · rintro ⟨hd, ht⟩
      have hx : x ≠ -1 := by
        rintro rfl
        exact hd 0 (by norm_num)
      exact ⟨hx, tendsto_nhds_unique ht (ratioLimit hx)⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨ratioDenominator hx, ratioLimit hx⟩
  · intro x hx
    refine ⟨?_, fun hn => (ratioContinuous hx hn).continuousWithinAt⟩
    rintro hc rfl
    have hj : JumpAt PowerRatioValue ({-1} : Set ℝ)ᶜ 1 := ⟨hx, 1, ratioJump⟩
    exact p353_l28 hj ⟨_, continuousWithinAt_sdiff_self.mpr hc⟩

abbrev PowerRatioDomainValuesAndUniqueJump := exercise_5_9_9

end
end Bruckner.ElementaryRealAnalysis.Chapter05
