import Bruckner.ElementaryRealAnalysis.Chapter02.UpperLowerArithmetic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Positivity

/-! # §2.13 · Extreme limits of arithmetic means (PDF 117) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology ExtremeLimits
noncomputable section

abbrev termMeans (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), a i) / ((n + 1 : ℕ) : ℝ)

private theorem mean_limit {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    Tendsto (termMeans a) atTop (𝓝 L) := by
  apply (h.cesaro.comp (tendsto_add_atTop_nat 1)).congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, termMeans, div_eq_mul_inv, mul_comm]

private theorem mean_mono {a b : ℕ → ℝ} (h : ∀ i, a i ≤ b i) :
    ∀ᶠ n in atTop, termMeans a n ≤ termMeans b n := by
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem exercise_2_13_17 (a : ℕ → ℝ) :
    seqLower a ≤ seqLower (termMeans a) ∧
    seqLower (termMeans a) ≤ seqUpper (termMeans a) ∧
    seqUpper (termMeans a) ≤ seqUpper a := by
  refine ⟨?_, theorem_2_46 _, ?_⟩
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    have ht : Tendsto (fun i => min (a i) r) atTop (𝓝 r) := by
      apply tendsto_const_nhds.congr'
      exact (above hr').mono fun _ hi => (min_eq_right hi.le).symm
    have hm := mean_mono (a := fun i => min (a i) r) (b := a) fun _ => min_le_left _ _
    exact hr.not_ge (((theorem_2_48 _ _).mp (mean_limit ht)).2.ge.trans
      (exercise_2_13_5 _ _ hm).2)
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    have ht : Tendsto (fun i => max (a i) r) atTop (𝓝 r) := by
      apply tendsto_const_nhds.congr'
      exact (below hr).mono fun _ hi => (max_eq_right hi.le).symm
    have hm := mean_mono (a := a) (b := fun i => max (a i) r) fun _ => le_max_left _ _
    exact hr'.not_ge ((exercise_2_13_5 _ _ hm).1.trans
      ((theorem_2_48 _ _).mp (mean_limit ht)).1.le)

abbrev ExtremeLimitsEncloseArithmeticMeans := exercise_2_13_17

/- Prescribe partial sums first: the means will alternate between the
two signs, whereas the differences eventually exceed both in magnitude. -/
private def signedTotal (n : ℕ) : ℝ := if Even n then (n : ℝ) else -(n : ℝ)
private def signedStep (n : ℕ) : ℝ := signedTotal (n + 1) - signedTotal n

private theorem signed_mean (n : ℕ) :
    termMeans signedStep n = if Even n then -1 else 1 := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold termMeans signedStep
  rw [Finset.sum_range_sub signedTotal, show signedTotal 0 = 0 by simp [signedTotal], sub_zero]
  by_cases he : Even n
  · rw [signedTotal, if_neg (fun h => (Nat.even_add_one.mp h) he), if_pos he, neg_div,
      div_self hn]
  · rw [signedTotal, if_pos (Nat.even_add_one.mpr he), if_neg he, div_self hn]

theorem exercise_2_13_17_strict :
    ∃ a : ℕ → ℝ, seqLower a < seqLower (termMeans a) ∧
      seqLower (termMeans a) < seqUpper (termMeans a) ∧
      seqUpper (termMeans a) < seqUpper a := by
  have hm : seqUpper (termMeans signedStep) = ((1 : ℝ) : EReal) ∧
      seqLower (termMeans signedStep) = ((-1 : ℝ) : EReal) := by
    refine attained ?_ (Nat.frequently_even.mono fun n hn => (signed_mean n).trans (if_pos hn))
      (Nat.frequently_odd.mono fun n hn => (signed_mean n).trans
        (if_neg (Nat.not_even_iff_odd.mpr hn)))
    intro n
    rw [signed_mean]
    split <;> norm_num
  have hl : seqLower signedStep ≤ ((-2 : ℝ) : EReal) := by
    apply lower_le
    refine (Nat.frequently_even.and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro n ⟨he, hn⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [signedStep, signedTotal, Nat.even_add_one, not_not, if_pos he,
      if_neg (not_not.mpr he), Nat.cast_add, Nat.cast_one]
    linarith
  have hu : ((2 : ℝ) : EReal) ≤ seqUpper signedStep := by
    apply le_upper
    refine (Nat.frequently_odd.and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro n ⟨ho, hn⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have he := Nat.not_even_iff_odd.mpr ho
    simp only [signedStep, signedTotal, Nat.even_add_one, if_pos he,
      if_neg he, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨signedStep, ?_, ?_, ?_⟩
  · rw [hm.2]
    exact hl.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  · rw [hm.1, hm.2, EReal.coe_lt_coe_iff]; norm_num
  · rw [hm.1]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hu

abbrev StrictArithmeticMeanChain := exercise_2_13_17_strict

end
end Bruckner.ElementaryRealAnalysis.Chapter02
