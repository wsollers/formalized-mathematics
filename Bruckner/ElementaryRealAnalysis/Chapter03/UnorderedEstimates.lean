import Bruckner.ElementaryRealAnalysis.Chapter03.Unordered
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# §3.3.1 · The cutoff sequence and the size of level sets

Cutoff `I n` has tolerance `1/(n+1)`. In the rank construction `n = 0`
is likewise the first rank; it contains the terms of magnitude above one.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

variable {ι : Type*}

theorem p137_l26 {a : ι → ℝ} {x : ℝ} (ha : HasSum a x) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Finset ι, |(∑ i ∈ I, a i) - x| < ε / 2 ∧
      ∀ J : Finset ι, Disjoint J I →
        |((∑ i ∈ J, a i) + ∑ i ∈ I, a i) - x| < ε / 2 ∧ |∑ i ∈ J, a i| < ε := by
  classical
  obtain ⟨I, hI⟩ := (p135_l20 a x).mp ha _ (half_pos hε)
  have hi := hI I (Finset.Subset.refl _)
  refine ⟨I, hi, fun J hJ => ?_⟩
  have hj := hI (J ∪ I) subset_union_right
  rw [sum_union hJ] at hj
  refine ⟨hj, ?_⟩
  rw [abs_lt] at hi hj ⊢
  constructor <;> linarith

abbrev TwoHalfErrorsControlDisjointSum := @p137_l26

theorem p138_l21 {a : ι → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ I : Finset ι, ∀ J : Finset ι, Disjoint J I → |∑ i ∈ J, a i| < ε) :
    ∃ I : ℕ → Finset ι, Monotone I ∧ ∀ n : ℕ, ∀ J : Finset ι, Disjoint J (I n) →
      |∑ i ∈ J, a i| < 1 / ((n : ℝ) + 1) := by
  classical
  have H (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
  let K (n : ℕ) := Classical.choose (H n)
  refine ⟨fun n => (range (n + 1)).biUnion K, ?_, ?_⟩
  · intro n m hnm
    exact biUnion_subset_biUnion_of_subset_left K (range_mono (Nat.succ_le_succ hnm))
  · intro n J hJ
    exact Classical.choose_spec (H n) J
      (hJ.mono_right (subset_biUnion_of_mem K (mem_range.mpr (Nat.lt_succ_self n))))

abbrev IncreasingUnorderedCutoffs := @p138_l21

theorem p138_l41 {a : ι → ℝ} {I : ℕ → Finset ι} (hI : Monotone I)
    (h : ∀ n : ℕ, ∀ J : Finset ι, Disjoint J (I n) → |∑ i ∈ J, a i| < 1 / ((n : ℝ) + 1)) :
    (∀ n m : ℕ, n ≤ m → |(∑ i ∈ I n, a i) - ∑ i ∈ I m, a i| < 1 / ((n : ℝ) + 1)) ∧
      CauchySeq (fun n => ∑ i ∈ I n, a i) ∧
      ∃ x : ℝ, Tendsto (fun n => ∑ i ∈ I n, a i) atTop (𝓝 x) := by
  classical
  have hb (n m : ℕ) (hnm : n ≤ m) :
      |(∑ i ∈ I n, a i) - ∑ i ∈ I m, a i| < 1 / ((n : ℝ) + 1) := by
    rw [abs_sub_comm, ← sum_sdiff_eq_sub (hI hnm)]
    exact h n _ sdiff_disjoint
  have hc : CauchySeq (fun n => ∑ i ∈ I n, a i) := by
    refine cauchySeq_of_le_tendsto_0' (fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro n m hnm
    rw [Real.dist_eq]
    exact (hb n m hnm).le
  exact ⟨hb, hc, cauchySeq_tendsto_of_complete hc⟩

abbrev CutoffSumsAreCauchy := @p138_l41

theorem p138_l67 {a : ι → ℝ} {I : ℕ → Finset ι} {x : ℝ}
    (h : ∀ n : ℕ, ∀ J : Finset ι, Disjoint J (I n) → |∑ i ∈ J, a i| < 1 / ((n : ℝ) + 1))
    (hx : Tendsto (fun n => ∑ i ∈ I n, a i) atTop (𝓝 x)) : HasSum a x := by
  classical
  apply (p135_l20 a x).mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp hx _ (half_pos hε)).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨I n, fun J hJ => ?_⟩
  have hd := h n (J \ I n) sdiff_disjoint
  rw [sum_sdiff_eq_sub hJ] at hd
  rw [← Real.dist_eq] at hd ⊢
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hd.trans hn') hn).trans_eq (add_halves ε))

abbrev CutoffLimitGivesUnorderedSum := @p138_l67

theorem p139_l23 {a : ι → ℝ} (ha : Summable a) :
    ∃ M : ℕ, 0 < M ∧ ∀ J : Finset ι, |∑ i ∈ J, a i| ≤ (M : ℝ) := by
  obtain ⟨b, hb, h⟩ := exercise_3_3_2 ha
  obtain ⟨M, hM⟩ := exists_nat_gt b
  exact ⟨M, Nat.cast_pos.mp (hb.trans hM), fun J => (h J).trans hM.le⟩

abbrev IntegerBoundOnUnorderedFiniteSums := @p139_l23

/-- A negative denominator does not give a finite threshold set, even
for the identically zero family. -/
theorem p139_l43_counterexample :
    Summable (fun _ : ℕ => (0 : ℝ)) ∧
    (∀ J : Finset ℕ, |∑ _i ∈ J, (0 : ℝ)| ≤ 1) ∧
    Set.Infinite {i : ℕ | 1 / (-1 : ℝ) < (fun _ : ℕ => (0 : ℝ)) i} := by
  refine ⟨summable_zero, by simp, ?_⟩
  have h : {i : ℕ | 1 / (-1 : ℝ) < (fun _ : ℕ => (0 : ℝ)) i} = Set.univ := by
    ext i
    norm_num
  rw [h]
  exact Set.infinite_univ

abbrev NegativeThresholdForZeroFamily := p139_l43_counterexample

private theorem thresholdCardBound {a : ι → ℝ} {M m : ℕ}
    (hM : ∀ J : Finset ι, ∑ i ∈ J, a i ≤ (M : ℝ)) (hm : 0 < m) :
    {i | 1 / (m : ℝ) < a i}.Finite ∧ {i | 1 / (m : ℝ) < a i}.ncard ≤ M * m := by
  let S := {i | 1 / (m : ℝ) < a i}
  have hb (J : Finset ι) (hJ : (J : Set ι) ⊆ S) : J.card ≤ M * m := by
    have h : (J.card : ℝ) / m ≤ M := calc
      (J.card : ℝ) / m = ∑ _i ∈ J, 1 / (m : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ i ∈ J, a i := sum_le_sum fun i hi => le_of_lt (hJ hi)
      _ ≤ M := hM J
    have h' := (div_le_iff₀ (show 0 < (m : ℝ) by positivity)).mp h
    exact_mod_cast h'
  have hs : S.Finite := by
    by_contra hinf
    obtain ⟨J, hJ, hj⟩ := Set.Infinite.exists_subset_card_eq hinf (M * m + 1)
    have := hb J hJ
    omega
  refine ⟨hs, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hs]
  exact hb hs.toFinset (by simp)

theorem p139_l43_corrected {a : ι → ℝ} {M m : ℕ}
    (hM : ∀ J : Finset ι, |∑ i ∈ J, a i| ≤ (M : ℝ)) (hm : 0 < m) :
    ({i | 1 / (m : ℝ) < a i}.Finite ∧ {i | 1 / (m : ℝ) < a i}.ncard ≤ M * m) ∧
    ({i | 1 / (m : ℝ) < -a i}.Finite ∧ {i | 1 / (m : ℝ) < -a i}.ncard ≤ M * m) := by
  constructor
  · exact thresholdCardBound (a := a) (fun J => (le_abs_self _).trans (hM J)) hm
  · refine thresholdCardBound (a := fun i => -a i) ?_ hm
    intro J
    rw [sum_neg_distrib]
    exact (neg_le_abs _).trans (hM J)

abbrev PositiveReciprocalThresholdCounts := @p139_l43_corrected

theorem p139_l46_counterexample :
    HasSum (fun n : ℕ => if n = 0 then (2 : ℝ) else 0) 2 ∧
    ¬ ∃ m : ℕ, 1 < m ∧ 1 / (m : ℝ) < 2 ∧ 2 ≤ 1 / ((m : ℝ) - 1) := by
  refine ⟨hasSum_ite_eq 0 2, ?_⟩
  rintro ⟨m, hm, _, h⟩
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have h' := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
    (show 1 ≤ (m : ℝ) - 1 by linarith)
  linarith

abbrev LargeTermOutsideReciprocalBands := p139_l46_counterexample

theorem p139_l46_corrected {x : ℝ} (hx : x ≠ 0) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < |x| ∧ (n = 0 ∨ |x| ≤ 1 / (n : ℝ)) := by
  classical
  have h := exists_nat_one_div_lt (abs_pos.mpr hx)
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases H : Nat.find h with
  | zero => exact Or.inl rfl
  | succ n =>
    right
    have hn := Nat.find_min h (show n < Nat.find h by omega)
    simpa only [Nat.cast_succ] using le_of_not_gt hn

abbrev ReciprocalRanksWithUnboundedFirstBand := @p139_l46_corrected

theorem p140_l04_ranks {a : ι → ℝ} (ha : Summable a) (n : ℕ) :
    {i | 1 / ((n : ℝ) + 1) < |a i| ∧ (n = 0 ∨ |a i| ≤ 1 / (n : ℝ))}.Finite := by
  obtain ⟨I, hI⟩ := (theorem_3_4 a).mp ha (1 / ((n : ℝ) + 1)) (by positivity)
  apply I.finite_toSet.subset
  intro i hi
  by_contra h
  have h' := hI {i} (disjoint_singleton_left.mpr h)
  rw [sum_singleton] at h'
  exact (not_lt_of_ge hi.1.le) h'

abbrev FiniteUnorderedRankBands := @p140_l04_ranks

end Bruckner.ElementaryRealAnalysis.Chapter03
