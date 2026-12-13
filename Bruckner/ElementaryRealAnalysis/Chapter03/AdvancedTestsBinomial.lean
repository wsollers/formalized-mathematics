import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsGauss
import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsSigned
import Mathlib.RingTheory.Binomial
import Mathlib.Data.Nat.Choose.Sum

/-! Example 3.42. At `x = 1` the signed coefficients, not just their sizes, matter. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset Advanced
open scoped Topology

noncomputable abbrev p183_l22 (m x : ℝ) (k : ℕ) : ℝ := Ring.choose m k * x ^ k

noncomputable abbrev BinomialSeriesTerm := p183_l22

namespace Advanced

noncomputable abbrev binSize (m : ℝ) (n : ℕ) := |Ring.choose m n|

lemma choose_step (m : ℝ) (n : ℕ) :
    Ring.choose m (n + 1) = Ring.choose m n * (m - n) / index n := by
  rw [eq_div_iff (index_pos n).ne', mul_comm]
  simpa only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel, Ring.choose_one_right, index] using
    Ring.choose_smul_choose m (Nat.le_succ n)

lemma binSize_pos {m : ℝ} (hm : ∀ n : ℕ, m ≠ n) (n : ℕ) : 0 < binSize m n := by
  apply abs_pos.mpr
  induction n with
  | zero => rw [Ring.choose_zero_right]; exact one_ne_zero
  | succ n ih =>
    rw [choose_step]
    exact div_ne_zero (mul_ne_zero ih (sub_ne_zero.mpr (hm n))) (index_pos n).ne'

lemma binSize_step {m : ℝ} {n : ℕ} (hm : m < n) :
    binSize m (n + 1) = binSize m n * ((n : ℝ) - m) / index n := by
  unfold binSize
  rw [choose_step, abs_div, abs_mul, abs_of_pos (index_pos _),
    abs_of_neg (sub_neg.mpr hm), neg_sub]

lemma binSize_identity {m : ℝ} (hm : m < 0) (n : ℕ) :
    binSize m n - binSize m (n + 1) = (m + 1) * binSize m n / index n := by
  rw [binSize_step (hm.trans_le (Nat.cast_nonneg _))]
  unfold index
  field_simp
  <;> ring

lemma negative_not_nat {m : ℝ} (hm : m < 0) (n : ℕ) : m ≠ n :=
  (hm.trans_le (Nat.cast_nonneg n)).ne

end Advanced

theorem p183_l23 (m x : ℝ) (n : ℕ) :
    BinomialSeriesTerm m x n = (∏ i ∈ range n, (m - i)) / (n.factorial : ℝ) * x ^ n := by
  have he : Ring.choose m n = (∏ i ∈ range n, (m - i)) / (n.factorial : ℝ) := by
    induction n with
    | zero => simp [Ring.choose_zero_right]
    | succ n ih =>
      have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      rw [choose_step, ih, prod_range_succ, Nat.factorial_succ]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, index]
      field_simp
  rw [BinomialSeriesTerm, p183_l22, he]

abbrev BinomialTermFallingProduct := p183_l23

theorem p183_l31 (m : ℕ) (x : ℝ) :
    (∀ k > m, BinomialSeriesTerm m x k = 0) ∧ OrderedSum (BinomialSeriesTerm m x) ((1 + x) ^ m) := by
  have hz (k : ℕ) (hk : m < k) : BinomialSeriesTerm m x k = 0 := by
    simp [BinomialSeriesTerm, p183_l22, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hk]
  have h : HasSum (BinomialSeriesTerm m x) (∑ k ∈ range (m + 1), BinomialSeriesTerm m x k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    exact hz k (by rw [mem_range] at hk; omega)
  have he : (∑ k ∈ range (m + 1), BinomialSeriesTerm m x k) = (1 + x) ^ m := by
    rw [add_comm (1 : ℝ) x, add_pow]
    apply sum_congr rfl
    intro k _
    simp [BinomialSeriesTerm, p183_l22, Ring.choose_natCast, mul_comm]
  rw [he] at h
  exact ⟨hz, h.tendsto_sum_nat⟩

abbrev NaturalExponentTerminates := p183_l31

theorem p183_l50 {m : ℝ} (hm : ∀ n : ℕ, m ≠ n) :
    ∀ᶠ n in atTop, ratio (binSize m) n = 1 - (m + 1) / index n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop m)]
    with n hn
  have hp := binSize_pos hm n
  rw [ratio, binSize_step hn]
  unfold index
  field_simp
  <;> ring

abbrev BinomialTailRatio := @p183_l50

theorem example_3_42 (m : ℝ) :
    (∃ s, OrderedSum (fun k => |BinomialSeriesTerm m 1 k|) s) ↔ 0 ≤ m := by
  have he (k : ℕ) : |BinomialSeriesTerm m 1 k| = binSize m k := by
    simp [BinomialSeriesTerm, p183_l22, binSize]
  simp_rw [he]
  by_cases hm : ∃ n : ℕ, m = n
  · obtain ⟨n, rfl⟩ := hm
    have hs : Summable (binSize n) := by
      apply summable_of_ne_finset_zero (s := range (n + 1))
      intro k hk
      have hnk : n < k := by rw [mem_range] at hk; omega
      simp [binSize, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hnk]
    exact iff_of_true ⟨_, hs.hasSum.tendsto_sum_nat⟩ (Nat.cast_nonneg _)
  · push Not at hm
    have ht := p183_l14 (a := binSize m) (l := m + 1) (φ := fun _ => 0) (M := 0)
      (binSize_pos hm) (.of_forall fun _ => by simp)
      ((p183_l50 hm).mono fun n hn => by simpa using hn)
    rw [ht]
    have hm0 : m ≠ 0 := by simpa using hm 0
    constructor
    · intro h; linarith
    · intro h; linarith [lt_of_le_of_ne h hm0.symm]

abbrev BinomialAbsoluteEndpoint := example_3_42

theorem p184_l07 : BinomialSeriesTerm 0 1 0 = 1 ∧
    (∀ n, BinomialSeriesTerm 0 1 (n + 1) = 0) ∧ OrderedSum (BinomialSeriesTerm 0 1) 1 := by
  refine ⟨by simp [BinomialSeriesTerm, p183_l22, Ring.choose_zero_right],
    fun n => by simp [BinomialSeriesTerm, p183_l22], ?_⟩
  simpa only [Nat.cast_zero, pow_zero] using (p183_l31 0 1).2

abbrev ZeroExponentBinomialSeries := p184_l07

theorem p184_l08 {m : ℝ} (hm : m < 0) :
    (∀ n, BinomialSeriesTerm m 1 n = alternating (binSize m) n) ∧
    (¬ ∃ s, OrderedSum (fun k => |BinomialSeriesTerm m 1 k|) s) ∧
    ((∃ s, OrderedSum (BinomialSeriesTerm m 1) s) ↔ -1 < m) := by
  have hp := binSize_pos (negative_not_nat hm)
  have he (n : ℕ) : Ring.choose m n = (-1 : ℝ) ^ n * binSize m n := by
    induction n with
    | zero => simp [binSize, Ring.choose_zero_right]
    | succ n ih =>
      rw [choose_step, ih, binSize_step (hm.trans_le (Nat.cast_nonneg n)), pow_succ]
      ring
  have he' (n : ℕ) : BinomialSeriesTerm m 1 n = alternating (binSize m) n := by
    simpa only [BinomialSeriesTerm, p183_l22, alternating, one_pow, mul_one] using he n
  refine ⟨he', fun h => hm.not_ge ((example_3_42 m).mp h), ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    by_contra! h
    have hle (n : ℕ) : 1 ≤ binSize m n := by
      induction n with
      | zero => simp [binSize, Ring.choose_zero_right]
      | succ n ih =>
        have hn := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith : m + 1 ≤ 0) (hp n).le) (index_pos n).le
        linarith [binSize_identity hm n]
    have bad : (1 : ℝ) ≤ |(0 : ℝ)| := by
      apply ge_of_tendsto' (p149_l27 hs).abs
      intro n
      simpa only [BinomialSeriesTerm, p183_l22, one_pow, mul_one, binSize] using hle n
    norm_num at bad
  · intro h
    have hm1 : 0 < m + 1 := by linarith
    have hmono : Antitone (binSize m) := by
      apply antitone_nat_of_succ_le
      intro n
      apply sub_nonneg.mp
      rw [binSize_identity hm]
      exact (div_pos (mul_pos hm1 (hp n)) (index_pos n)).le
    have hl := tendsto_atTop_ciInf hmono
      (show BddBelow (Set.range (binSize m)) from ⟨0, by rintro _ ⟨n, rfl⟩; exact (hp n).le⟩)
    have hzero : (⨅ n, binSize m n) = 0 := by
      have hnn := ge_of_tendsto' hl (fun n => (hp n).le)
      by_contra hne
      have hc := mul_pos hm1 (lt_of_le_of_ne hnn (Ne.symm hne))
      have hd : Summable (fun n => binSize m n - binSize m (n + 1)) := by
        apply summable_of_sum_range_le (c := binSize m 0)
          (fun k => sub_nonneg.mpr (hmono (Nat.le_succ k)))
        intro n
        rw [sum_range_sub']
        exact sub_le_self _ (hp n).le
      apply harmonic
      rw [nonneg_iff (fun n => (one_div_pos.mpr (index_pos n)).le)]
      apply compare_sum (fun n => (one_div_pos.mpr (index_pos n)).le)
        (hd.div_const ((m + 1) * (⨅ n, binSize m n)))
      filter_upwards with n
      rw [binSize_identity hm, le_div_iff₀ hc, one_div_mul_eq_div,
        div_le_div_iff_of_pos_right (index_pos n)]
      exact mul_le_mul_of_nonneg_left (hmono.le_of_tendsto hl n) hm1.le
    rw [hzero] at hl
    rw [funext he']
    exact (exercise_3_6_17 hmono hl).2

abbrev NegativeExponentBinomialEndpoint := @p184_l08

end Bruckner.ElementaryRealAnalysis.Chapter03
