import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Prod

/-! Exercise 3.5.5 and Note 52. Deleting zero leaves nine rather than eight
possible initial digits. The remaining places always have nine choices. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Finset

namespace Criteria

abbrev DecimalBlock (d p : ℕ) : Finset ℕ :=
  (Ico (10 ^ p) (10 ^ (p + 1))).filter (fun n => d ∉ Nat.digits 10 n)

noncomputable abbrev retained (d n : ℕ) : ℝ :=
  if d ∉ Nat.digits 10 n then 1 / (n : ℝ) else 0

private theorem nextBlock (d p : ℕ) (hd : d < 10) :
    (DecimalBlock d (p + 1)).card = (DecimalBlock d p).card * 9 := by
  let D := (range 10).erase d
  have hc : D.card = 9 := by
    rw [show D = (range 10).erase d from rfl, card_erase_of_mem (mem_range.mpr hd), card_range]
  have hp : 0 < (10 : ℕ) ^ p := by positivity
  rw [← hc, ← card_product]
  symm
  refine card_bij (fun z _ => z.2 + 10 * z.1) ?_ ?_ ?_
  · rintro ⟨n, r⟩ h
    simp only [DecimalBlock, D, mem_product, mem_filter, mem_Ico, mem_erase, mem_range] at h
    rcases h with ⟨⟨⟨hn, hn'⟩, hdn⟩, hdr, hr⟩
    apply mem_filter.mpr
    constructor
    · rw [mem_Ico]
      simp only [pow_succ] at hn' ⊢
      omega
    · rw [Nat.digits_add 10 (by decide) r n hr (Or.inr (by omega))]
      exact fun hx => (List.mem_cons.mp hx).elim (Ne.symm hdr) hdn
  · rintro ⟨n, r⟩ h ⟨m, s⟩ h' he
    have hr : r < 10 := mem_range.mp (mem_of_mem_erase (mem_product.mp h).2)
    have hs : s < 10 := mem_range.mp (mem_of_mem_erase (mem_product.mp h').2)
    change r + 10 * n = s + 10 * m at he
    exact Prod.ext (show n = m by omega) (show r = s by omega)
  · intro n hn
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    rw [mem_Ico] at hn
    simp only [pow_succ] at hn
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : n ≠ 0),
      List.mem_cons, not_or] at hdn
    refine ⟨(n / 10, n % 10), ?_, ?_⟩
    · simp only [DecimalBlock, D, mem_product, mem_filter, mem_Ico, pow_succ, mem_erase, mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, hdn.2⟩, Ne.symm hdn.1, Nat.mod_lt _ (by decide)⟩
    · exact Nat.mod_add_div n 10

theorem blockCount (d p : ℕ) (hd : d < 10) :
    (DecimalBlock d p).card = (if d = 0 then 9 else 8) * 9 ^ p := by
  induction p with
  | zero =>
    have h : DecimalBlock d 0 = (Ico 1 10).erase d := by
      ext n
      change n ∈ (Ico 1 10).filter (fun i => d ∉ Nat.digits 10 i) ↔ _
      by_cases hn : n ∈ Ico 1 10
      · obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
        rw [mem_filter, mem_erase, Nat.digits_of_lt _ _ (by omega) h₂]
        simp [hn, eq_comm]
      · simp [mem_filter, mem_erase, hn]
    rw [h, pow_zero, mul_one]
    by_cases h0 : d = 0
    · rw [erase_eq_of_notMem (show d ∉ Ico 1 10 by simp [h0]), Nat.card_Ico, if_pos h0]
    · have hd' : d ∈ Ico 1 10 := mem_Ico.mpr ⟨by omega, hd⟩
      rw [card_erase_of_mem hd', Nat.card_Ico, if_neg h0]
  | succ p ih => rw [nextBlock d p hd, ih, pow_succ, mul_assoc]

private theorem blockBound (d p : ℕ) (hd : d < 10) :
    ∑ n ∈ Ico (10 ^ p) (10 ^ (p + 1)), retained d n ≤
      (if d = 0 then (9 : ℝ) else 8) * (9 / 10 : ℝ) ^ p := by
  unfold retained
  rw [← sum_filter]
  calc
    _ ≤ ∑ _n ∈ DecimalBlock d p, 1 / (10 : ℝ) ^ p := by
      apply sum_le_sum
      intro n hn
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, blockCount d p hd, div_pow]
      split <;> push_cast <;> ring

theorem allBlocks (d : ℕ) (hd : d < 10) :
    ∃ x, OrderedSum (fun k => retained d (k + 1)) x ∧
      x ≤ (if d = 0 then (9 : ℝ) else 8) * 10 := by
  let c : ℝ := if d = 0 then 9 else 8
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  have h0 : ∀ n, 0 ≤ retained d n := by intro n; unfold retained; split <;> positivity
  have major (p : ℕ) :
      ∑ n ∈ range (10 ^ p), retained d n ≤ ∑ i ∈ range p, c * (9 / 10 : ℝ) ^ i := by
    induction p with
    | zero => simp [retained]
    | succ p ih =>
      have hp : (10 : ℕ) ^ p ≤ 10 ^ (p + 1) := by rw [pow_succ]; omega
      rw [← sum_range_add_sum_Ico _ hp, sum_range_succ]
      exact add_le_add ih (blockBound d p hd)
  have bound (n : ℕ) : ∑ k ∈ range n, retained d k ≤ c * 10 := by
    have hp : n < 10 ^ n := Nat.lt_pow_self (by decide : 1 < 10)
    refine ((sum_le_sum_of_subset_of_nonneg (range_mono hp.le)
      (fun k _ _ => h0 k)).trans (major n)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one (by norm_num : 0 ≤ (9 / 10 : ℝ))
      (by norm_num)).trans (by norm_num)
  have hs := summable_of_sum_range_le h0 bound
  refine ⟨_, ?_, hs.tsum_le_of_sum_range_le bound⟩
  apply HasSum.tendsto_sum_nat
  apply (hasSum_nat_add_iff (f := retained d) 1).mpr
  simpa [retained] using hs.hasSum

end Criteria

theorem note_3_5_5 {d : ℕ} (h0 : d ≠ 0) (hd : d < 10) :
    (∀ p, (Criteria.DecimalBlock d p).card = 8 * 9 ^ p) ∧
    OrderedSum (fun p => 8 * (9 / 10 : ℝ) ^ p) 80 ∧
    ∃ x, OrderedSum (fun k => Criteria.retained d (k + 1)) x ∧ x ≤ 80 := by
  refine ⟨fun p => by rw [Criteria.blockCount d p hd, if_neg h0], ?_, ?_⟩
  · have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (9 / 10 : ℝ))
      (by norm_num)).mul_left 8
    norm_num at h
    exact h.tendsto_sum_nat
  · obtain ⟨x, hx, hb⟩ := Criteria.allBlocks d hd
    exact ⟨x, hx, by norm_num [h0] at hb ⊢; exact hb⟩

abbrev NonzeroDigitDeletionCountAndBound := @note_3_5_5

theorem exercise_3_5_5 (d : ℕ) (hd : d < 10) :
    (∃ x, OrderedSum (fun k => Criteria.retained d (k + 1)) x) ∧
    ∀ u : ℕ → ℕ, StrictMono u → (∀ k, 0 < u k ∧ d ∉ Nat.digits 10 (u k)) →
      ∃ x, OrderedSum (fun k => 1 / (u k : ℝ)) x := by
  obtain ⟨x, hx, _⟩ := Criteria.allBlocks d hd
  refine ⟨⟨_, hx⟩, fun u hu hdigit => ?_⟩
  have h0 (n : ℕ) : 0 ≤ Criteria.retained d (n + 1) := by
    unfold Criteria.retained
    split <;> positivity
  have hs : Summable (Criteria.retained d) :=
    (summable_nat_add_iff 1).mp ((Criteria.nonneg h0).mp ⟨x, hx⟩)
  have h : Summable (fun k => 1 / (u k : ℝ)) :=
    (hs.comp_injective hu.injective).congr (fun k => if_pos (hdigit k).2)
  exact ⟨_, h.hasSum.tendsto_sum_nat⟩

abbrev HarmonicSeriesOmittingADigit := exercise_3_5_5

end Bruckner.ElementaryRealAnalysis.Chapter03
