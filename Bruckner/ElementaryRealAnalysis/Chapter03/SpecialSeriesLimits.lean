import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exercises 3.4.22–23 and 3.4.27–28. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

/-- Fixed-point arithmetic, discarding fractions of a grid unit at each step. -/
theorem exercise_3_4_22 (b : ℕ) (hb : 0 < b) :
    let s := fun n => ∑ k ∈ range n, (⌊(b : ℝ) / (k + 1)⌋₊ : ℝ) / b
    s 1 = 1 ∧ (∀ n, s (n + 1) = s n + (⌊(b : ℝ) / (n + 1)⌋₊ : ℝ) / b) ∧
      (∀ n, b ≤ n → s (n + 1) = s n) ∧
      StrictMono (fun n => ∑ k ∈ range n, HarmonicTerm k) ∧
      Tendsto (fun n => ∑ k ∈ range n, HarmonicTerm k) atTop atTop := by
  refine ⟨?_, fun n => sum_range_succ _ n, ?_, p147_l17.1, p147_l17.2.2⟩
  · simp [hb.ne']
  · intro n hn
    have h : (b : ℝ) / (n + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.lt_succ_of_le hn
    dsimp only
    rw [sum_range_succ, Nat.floor_eq_zero.mpr h, Nat.cast_zero, zero_div, add_zero]

abbrev FinitePrecisionHarmonicStagnation := exercise_3_4_22

theorem exercise_3_4_23 (a : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    OrderedSum a x ↔ OrderedSum (fun k => a (m + k)) (x - ∑ i ∈ range m, a i) := by
  exact p145_l26 a m x

abbrev ExactValueAfterRemovingPrefix := exercise_3_4_23

/-- Negative shifts need terms at nonpositive book indices. Here `a 1` is the first term. -/
theorem exercise_3_4_23_integer (a : ℤ → ℝ) (m : ℤ) (x : ℝ) :
    OrderedSum (fun k => a ((k : ℤ) + 1)) x ↔
    OrderedSum (fun k => a (m + k + 1))
      (x - (∑ k ∈ range m.toNat, a ((k : ℤ) + 1)) +
        ∑ k ∈ range (-m).toNat, a (m + k + 1)) := by
  rcases le_total 0 m with h | h
  · have hm : (-m).toNat = 0 := by omega
    rw [hm, sum_range_zero, add_zero, p145_l26 (fun k => a ((k : ℤ) + 1)) m.toNat]
    simp only [Nat.cast_add, Int.toNat_of_nonneg h]
  · have hm : m.toNat = 0 := by omega
    rw [hm, sum_range_zero, sub_zero]
    rw [p145_l26 (fun k => a (m + k + 1)) (-m).toNat]
    simp only [Nat.cast_add, Int.toNat_of_nonneg (neg_nonneg.mpr h), ← add_assoc,
      add_neg_cancel, zero_add, add_sub_cancel_right]

abbrev ExactValueForSignedShift := exercise_3_4_23_integer

theorem exercise_3_4_27_necessary :
    ∃ (a : ℕ → ℝ) (x : ℝ), OrderedSum a x ∧
      ¬ Tendsto (fun k : ℕ => ((k : ℝ) + 1) * a k) atTop (𝓝 0) := by
  obtain ⟨x, _, hx, _⟩ := p148_l04
  refine ⟨AlternatingHarmonicTerm, x, hx, ?_⟩
  have he : (fun k : ℕ => ((k : ℝ) + 1) * AlternatingHarmonicTerm k) =
      fun k : ℕ => (-1 : ℝ) ^ k := by
    funext k
    unfold AlternatingHarmonicTerm p147_l32 HarmonicTerm p147_l14
    field_simp
  rw [he, tendsto_pow_atTop_nhds_zero_iff]
  norm_num

abbrev WeightedTermDecayIsNotNecessary := exercise_3_4_27_necessary

theorem exercise_3_4_27_sufficient :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧
      Tendsto (fun k : ℕ => ((k : ℝ) + 1) * a k) atTop (𝓝 0) ∧
      Tendsto (fun n => ∑ k ∈ range n, a k) atTop atTop := by
  let H (n : ℕ) := 1 + ∑ k ∈ range n, HarmonicTerm k
  let a (k : ℕ) := Real.log (H (k + 1) / H k)
  have hp (n : ℕ) : 0 < H n := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => ?_)
    unfold HarmonicTerm p147_l14
    positivity
  have hs (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := by
    unfold H
    rw [sum_range_succ, ← add_assoc] <;> rfl
  have ht : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) p147_l17.2.2
  have ha (k : ℕ) : 0 ≤ a k := by
    apply Real.log_nonneg
    rw [one_le_div (hp k), hs]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨a, ha, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ht.const_div_atTop 1) (fun k => mul_nonneg (by positivity) (ha k)) ?_
    intro k
    calc
      _ ≤ ((k : ℝ) + 1) * (H (k + 1) / H k - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp _) (hp _)))
          (by positivity)
      _ = 1 / H k := by
        rw [hs]
        have := hp k
        field_simp
        ring
  · have he (n : ℕ) : ∑ k ∈ range n, a k = Real.log (H n) := by
      calc
        _ = ∑ k ∈ range n, (Real.log (H (k + 1)) - Real.log (H k)) :=
          sum_congr rfl fun k _ => Real.log_div (hp _).ne' (hp _).ne'
        _ = _ := by rw [sum_range_sub (fun k => Real.log (H k))]; simp [H]
    simp_rw [he]
    exact Real.tendsto_log_atTop.comp ht

abbrev WeightedTermDecayIsNotSufficient := exercise_3_4_27_sufficient

theorem exercise_3_4_28_counterexample :
    (0 : ℝ) ∈ Set.Ico (0 / 2 : ℝ) ((0 + 1) / 2) ∧
    (0 : ℝ) ∉ Set.Ico ((0 - 1) / 2 : ℝ) (0 / 2) := by
  norm_num [Set.mem_Ico]

abbrev FirstDigitZeroContradictsPrintedSecondInterval := exercise_3_4_28_counterexample

private theorem digitCell {p : ℕ} [NeZero p] {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    let s := ∑ i ∈ range n, ((Real.digits x p i).val : ℝ) / (p : ℝ) ^ (i + 1)
    x ∈ Set.Ico s (s + 1 / (p : ℝ) ^ n) := by
  have hp : 0 < (p : ℝ) ^ n := by have := NeZero.pos p; positivity
  have hf := Real.ofDigits_digits_sum_eq (b := p) hx n
  have hu := Nat.lt_floor_add_one ((p : ℝ) ^ n * x)
  rw [← hf] at hu
  simp only [div_eq_mul_inv, one_mul]
  refine ⟨Real.sum_ofDigitsTerm_digits_le hx n, ?_⟩
  rw [← mul_lt_mul_iff_right₀ hp, mul_add, mul_inv_cancel₀ hp.ne']
  exact hu

theorem note_3_4_28 {p : ℕ} [NeZero p] {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    |x - ∑ i ∈ range n, ((Real.digits x p i).val : ℝ) / (p : ℝ) ^ (i + 1)| ≤
      1 / (p : ℝ) ^ n := by
  obtain ⟨hl, hu⟩ := digitCell (p := p) hx n
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

abbrev BasePDigitErrorBound := @note_3_4_28

theorem exercise_3_4_28_corrected (p : ℕ) (hp : 2 ≤ p) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ∃ d : ℕ → Fin p,
      (∀ n,
        let s := ∑ i ∈ range n, ((d i).val : ℝ) / (p : ℝ) ^ (i + 1)
        x ∈ Set.Ico (s + (d n).val / (p : ℝ) ^ (n + 1))
          (s + ((d n).val + 1 : ℝ) / (p : ℝ) ^ (n + 1))) ∧
      OrderedSum (fun i => ((d i).val : ℝ) / (p : ℝ) ^ (i + 1)) x := by
  letI : NeZero p := ⟨by omega⟩
  refine ⟨Real.digits x p, ?_, ?_⟩
  · intro n
    have h := digitCell (p := p) hx (n + 1)
    simpa only [sum_range_succ, add_div, add_assoc] using h
  · simpa only [div_eq_mul_inv, Real.ofDigitsTerm] using
      (Real.hasSum_ofDigitsTerm_digits x (b := p) hp hx).tendsto_sum_nat

abbrev BasePExpansionByZeroBasedSubdivision := @exercise_3_4_28_corrected

end Bruckner.ElementaryRealAnalysis.Chapter03
