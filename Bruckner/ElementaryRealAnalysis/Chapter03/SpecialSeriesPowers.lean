import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries

/-! Power sums, including the dyadic argument of Exercises 3.4.24–25. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

noncomputable abbrev p148_l17 (p : ℝ) (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) ^ p)

noncomputable abbrev PHarmonicTerm := p148_l17

theorem p148_l28_counterexample (p : ℝ) :
    PHarmonicTerm p 0 = HarmonicTerm 0 := by
  simp [PHarmonicTerm, p148_l17, HarmonicTerm, p147_l14]

abbrev FirstPHarmonicTermIsIndependentOfExponent := p148_l28_counterexample

theorem p148_l28_corrected (p : ℝ) {k : ℕ} (hk : 0 < k) :
    (p < 1 → HarmonicTerm k < PHarmonicTerm p k) ∧
    (1 < p → PHarmonicTerm p k < HarmonicTerm k) := by
  have h : 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  unfold PHarmonicTerm p148_l17 HarmonicTerm p147_l14
  constructor
  · intro hp
    apply one_div_lt_one_div_of_lt (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt h hp
  · intro hp
    apply one_div_lt_one_div_of_lt (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt h hp

abbrev ComparePHarmonicTermsAfterFirst := @p148_l28_corrected

theorem exercise_3_4_25 {p : ℝ} (_hp : 0 < p) (hp' : p ≤ 1) :
    Tendsto (fun n => ∑ k ∈ range n, PHarmonicTerm p k) atTop atTop := by
  refine tendsto_atTop_mono (fun n => sum_le_sum fun k _ => ?_) p147_l17.2.2
  unfold PHarmonicTerm p148_l17 HarmonicTerm p147_l14
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (k : ℝ) + 1 by simp) hp'

abbrev PHarmonicDivergenceByComparison := @exercise_3_4_25

private theorem dyadicRatio (p : ℝ) (j : ℕ) :
    (2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ p = ((2 : ℝ) ^ (1 - p)) ^ j := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_pow,
    ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num), mul_comm p]

theorem p148_l35 {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∑ k ∈ range (2 ^ n - 1), PHarmonicTerm p k ≤
      ∑ j ∈ range n, ((2 : ℝ) ^ (1 - p)) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < (2 : ℕ) ^ n := by positivity
    rw [show (2 : ℕ) ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n by rw [pow_succ]; omega,
      sum_range_add, sum_range_succ]
    refine add_le_add ih ?_
    calc
      _ ≤ ∑ _k ∈ range (2 ^ n), 1 / (((2 : ℝ) ^ n) ^ p) := by
        refine sum_le_sum fun k _ => ?_
        apply one_div_le_one_div_of_le (by positivity)
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        exact_mod_cast (show 2 ^ n ≤ (2 ^ n - 1) + k + 1 by omega)
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_div_assoc, mul_one, dyadicRatio]

abbrev DyadicPHarmonicPrefixEstimate := @p148_l35

theorem note_3_4_24 {p : ℝ} (hp : 1 < p) :
    let B := (2 : ℝ) ^ (p - 1) / (2 ^ (p - 1) - 1)
    OrderedSum (fun j => (2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ p) B ∧
      OrderedSum (fun j => ((2 : ℝ) ^ (1 - p)) ^ j) B ∧
      B = 1 / (1 - (2 : ℝ) ^ (1 - p)) ∧
      ∀ n : ℕ, ∑ k ∈ range (2 ^ n - 1), PHarmonicTerm p k ≤ B := by
  let q := (2 : ℝ) ^ (1 - p)
  have hq : |q| < 1 := by
    rw [abs_of_pos (by unfold q; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he : (2 : ℝ) ^ (p - 1) / (2 ^ (p - 1) - 1) = 1 / (1 - q) := by
    have ht : 1 < (2 : ℝ) ^ (p - 1) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < p - 1)
    have hne := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hq)
    rw [div_eq_div_iff (sub_pos.mpr ht).ne' hne.ne']
    unfold q
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (by norm_num)]
    have ht' := zero_lt_one.trans ht
    field_simp
    <;> ring
  have hs := (p146_l47 q _).mpr ⟨hq, he⟩
  refine ⟨?_, hs, he, fun n => (p148_l35 hp n).trans ?_⟩
  · simp_rw [dyadicRatio]
    exact hs
  · have hm : Monotone (fun n => ∑ j ∈ range n, q ^ j) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (by unfold q; positivity)
    exact hm.ge_of_tendsto hs n

abbrev PHarmonicGeometricMajorant := @note_3_4_24

theorem p149_l04 {p : ℝ} (hp : 1 < p) :
    StrictMono (fun n => ∑ k ∈ range n, PHarmonicTerm p k) ∧
    ∀ n, ∑ k ∈ range n, PHarmonicTerm p k ≤ 1 / (1 - (2 : ℝ) ^ (1 - p)) := by
  have hm : StrictMono (fun n => ∑ k ∈ range n, PHarmonicTerm p k) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [sum_range_succ]
    exact lt_add_of_pos_right _ (by unfold PHarmonicTerm p148_l17; positivity)
  obtain ⟨_, _, he, hd⟩ := note_3_4_24 hp
  refine ⟨hm, fun n => ?_⟩
  have hn : n < (2 : ℕ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  exact (hm.monotone (show n ≤ 2 ^ n - 1 by omega)).trans ((hd n).trans_eq he)

abbrev PHarmonicPrefixesIncreaseAndAreBounded := @p149_l04

theorem exercise_3_4_24 {p : ℝ} (hp : 1 < p) : ∃ x, OrderedSum (PHarmonicTerm p) x := by
  obtain ⟨hm, hb⟩ := p149_l04 hp
  refine ⟨_, tendsto_atTop_ciSup hm.monotone ⟨1 / (1 - (2 : ℝ) ^ (1 - p)), ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact hb n

abbrev PHarmonicConvergenceByDyadicBlocks := @exercise_3_4_24

theorem p148_l31 {p : ℝ} (hp : 0 < p) :
    (∃ x, OrderedSum (PHarmonicTerm p) x) ↔ 1 < p := by
  refine ⟨?_, exercise_3_4_24⟩
  rintro ⟨x, hx⟩
  by_contra! h
  unfold OrderedSum definition_3_6 at hx
  obtain ⟨n, hn, hn'⟩ :=
    (((exercise_3_4_25 hp h).eventually (eventually_ge_atTop (x + 1))).and
      (hx.eventually (gt_mem_nhds (show x < x + 1 by linarith)))).exists
  exact (not_lt.mpr hn) hn'

abbrev PHarmonicConvergenceThreshold := @p148_l31

end Bruckner.ElementaryRealAnalysis.Chapter03
