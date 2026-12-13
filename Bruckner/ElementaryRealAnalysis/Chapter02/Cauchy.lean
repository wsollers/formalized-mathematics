import Bruckner.ElementaryRealAnalysis.Chapter02.Subsequences
import Bruckner.ElementaryRealAnalysis.Chapter02.SubsequencesParity
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Positivity

/-! # §2.12 · The Cauchy criterion (PDF 106–109)

Index zero is the first term, so a tail starting at index `N` starts at
position `N + 1`. In Example 2.42 the diameter is thus `2⁻ᴺ`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology Set

theorem p106_l10 (s : ℕ → ℝ) :
    (∃ l, Tendsto s atTop (𝓝 l)) ↔
      ∃ l : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |s n - l| < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq]

abbrev ConvergenceByAnEpsilonCenter := p106_l10

theorem p106_l17 (s : ℕ → ℝ) (hm : Monotone s ∨ Antitone s) :
    (∃ l, Tendsto s atTop (𝓝 l)) ↔ BddAbove (range s) ∧ BddBelow (range s) := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨hl.bddAbove_range, hl.bddBelow_range⟩
  · rintro ⟨hu, hl⟩
    rcases hm with hm | ha
    · exact ⟨_, tendsto_atTop_ciSup hm hu⟩
    · exact ⟨_, tendsto_atTop_ciInf ha hl⟩

abbrev MonotonicConvergenceByTwoSidedBounds := p106_l17

theorem p107_l05 (s : ℕ → ℝ) :
    CauchySeq s ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |s n - s m| < ε := by
  simp only [Metric.cauchySeq_iff, Real.dist_eq]

abbrev CauchyByEpsilonTails := p107_l05

theorem exercise_2_12_1 : CauchySeq (fun n : ℕ => 1 / (n + 1 : ℝ)) := by
  apply (p107_l05 _).mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have small (n : ℕ) (hn : N ≤ n) : 1 / (n + 1 : ℝ) < ε := by
    rw [one_div_lt (by positivity) he]
    linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
  refine ⟨N, fun n hn m hm => abs_lt.mpr ?_⟩
  constructor <;> linarith [small n hn, small m hm,
    show 0 < 1 / (n + 1 : ℝ) by positivity, show 0 < 1 / (m + 1 : ℝ) by positivity]

abbrev ReciprocalCauchyDirect := exercise_2_12_1

theorem p107_l07 :
    ∃ s : ℕ → Ioi (0 : ℝ), CauchySeq s ∧ ¬ ∃ l, Tendsto s atTop (𝓝 l) := by
  let s (n : ℕ) : Ioi (0 : ℝ) := ⟨1 / (n + 1 : ℝ), by show (0 : ℝ) < _; positivity⟩
  refine ⟨s, Metric.cauchySeq_iff.mpr ?_, ?_⟩
  · intro ε hε
    exact (Metric.cauchySeq_iff.mp exercise_2_12_1) ε hε
  · rintro ⟨l, hl⟩
    have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 l.val) :=
      (continuous_subtype_val.tendsto l).comp hl
    have hz := tendsto_nhds_unique ht tendsto_one_div_add_atTop_nhds_zero_nat
    exact (show 0 < l.val from l.property).ne hz.symm

abbrev CauchyWithoutLimitInPositiveRay := p107_l07

theorem p107_l10 (s : ℕ → ℝ) (l : ℝ) (hl : Tendsto s atTop (𝓝 l)) : CauchySeq s := by
  exact hl.cauchySeq

abbrev FiniteLimitGivesCauchy := p107_l10

theorem exercise_2_12_4 (s : ℕ → ℝ) (hs : CauchySeq s) :
    BddAbove (range s) ∧ BddBelow (range s) := by
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hs
  have hb (n : ℕ) : -R < s n - s 0 ∧ s n - s 0 < R := by
    rw [← abs_lt, ← Real.dist_eq]
    exact hR n 0
  refine ⟨⟨s 0 + R, ?_⟩, ⟨s 0 - R, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    linarith [(hb n).2]
  · rintro _ ⟨n, rfl⟩
    linarith [(hb n).1]

abbrev DirectCauchyBounds := exercise_2_12_4

theorem p107_l24 (s : ℕ → ℝ) (hs : CauchySeq s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l, Tendsto (s ∘ φ) atTop (𝓝 l) := by
  exact theorem_2_40 s (exercise_2_12_4 s hs)

abbrev CauchyHasConvergentSubsequence := p107_l24

theorem p107_l26 (s : ℕ → ℝ) (hs : CauchySeq s) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (l : ℝ) (hl : Tendsto (s ∘ φ) atTop (𝓝 l)) : Tendsto s atTop (𝓝 l) := by
  exact tendsto_nhds_of_cauchySeq_of_subseq hs hφ.tendsto_atTop hl

abbrev CauchyRecoversSubsequenceLimit := p107_l26

theorem theorem_2_41 (s : ℕ → ℝ) : (∃ l, Tendsto s atTop (𝓝 l)) ↔ CauchySeq s := by
  constructor
  · rintro ⟨l, hl⟩
    exact p107_l10 s l hl
  · intro hs
    obtain ⟨φ, hφ, l, hl⟩ := p107_l24 s hs
    exact ⟨l, p107_l26 s hs φ hφ l hl⟩

abbrev RealSequenceCauchyCriterion := theorem_2_41

theorem p108_l15 (n : ℕ) :
    successiveAverages 1 2 (n + 1) - successiveAverages 1 2 n = (-1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [successiveAverages]
  | succ n ih =>
    rw [successiveAverages, pow_succ]
    linarith

abbrev SignedAverageIncrements := p108_l15

theorem p108_l16 (n : ℕ) :
    |successiveAverages 1 2 (n + 1) - successiveAverages 1 2 n| = (1 / 2 : ℝ) ^ n := by
  rw [p108_l15, ← pow_abs]
  norm_num

abbrev ExactAverageStepLength := p108_l16

theorem p108_l17_counterexample (N : ℕ) :
    ¬ ∀ n ≥ N, ∀ m ≥ N, |successiveAverages 1 2 n - successiveAverages 1 2 m| <
      (1 / 2 : ℝ) ^ N := by
  intro h
  exact not_lt_of_ge (p108_l16 N).ge (h (N + 1) (Nat.le_succ _) N le_rfl)

abbrev AdjacentAveragesAttainTailBound := p108_l17_counterexample

theorem example_2_42 :
    let s := successiveAverages 1 2
    (∀ N, ∀ n ≥ N, ∀ m ≥ N, |s n - s m| ≤ (1 / 2 : ℝ) ^ N) ∧
      CauchySeq s ∧ ∃ l, Tendsto s atTop (𝓝 l) := by
  intro s
  have tail (N n : ℕ) (hn : N ≤ n) :
      s n ∈ Icc (min (s N) (s (N + 1))) (max (s N) (s (N + 1))) := by
    let S := Icc (min (s N) (s (N + 1))) (max (s N) (s (N + 1)))
    suffices s n ∈ S ∧ s (n + 1) ∈ S from this.1
    induction n, hn using Nat.le_induction with
    | base => exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, min_le_right _ _, le_max_right _ _⟩
    | succ n _ ih =>
      refine ⟨ih.2, ?_⟩
      have he : s (n + 2) = (s n + s (n + 1)) / 2 := by
        unfold s
        rw [successiveAverages]
      change s (n + 2) ∈ S
      rw [he]
      exact ⟨by linarith [ih.1.1, ih.2.1], by linarith [ih.1.2, ih.2.2]⟩
  have bound (N n : ℕ) (hn : N ≤ n) (m : ℕ) (hm : N ≤ m) :
      |s n - s m| ≤ (1 / 2 : ℝ) ^ N := by
    have h₁ := tail N n hn
    have h₂ := tail N m hm
    rw [← p108_l16 N]
    change |s n - s m| ≤ |s (N + 1) - s N|
    rcases le_total (s N) (s (N + 1)) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
      rw [min_eq_left h, max_eq_right h] at h₁ h₂
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
      rw [min_eq_right h, max_eq_left h] at h₁ h₂
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hc : CauchySeq s := by
    apply cauchySeq_of_le_tendsto_0 (fun N => (1 / 2 : ℝ) ^ N)
    · intro n m N hn hm
      rw [Real.dist_eq]
      exact bound N n hn m hm
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨bound, hc, (theorem_2_41 s).mpr hc⟩

abbrev AverageTailDiameterAndConvergence := example_2_42

theorem exercise_2_12_2 (s : ℕ → ℝ) (hs : CauchySeq s) (c : ℝ) :
    CauchySeq (fun n => c * s n) := by
  by_cases hc : c = 0
  · subst c
    simpa only [zero_mul] using (show CauchySeq (fun _ : ℕ => (0 : ℝ)) from
      tendsto_const_nhds.cauchySeq)
  have hp := abs_pos.mpr hc
  apply (p107_l05 _).mpr
  intro ε he
  obtain ⟨N, hN⟩ := (p107_l05 s).mp hs (ε / |c|) (div_pos he hp)
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [← mul_sub, abs_mul, mul_comm]
  exact (lt_div_iff₀ hp).mp (hN n hn m hm)

abbrev ScalarMultipleCauchyDirect := exercise_2_12_2

theorem exercise_2_12_3 (s t : ℕ → ℝ) (hs : CauchySeq s) (ht : CauchySeq t) :
    CauchySeq (fun n => s n + t n) := by
  exact hs.add ht

abbrev SumCauchyDirect := exercise_2_12_3

theorem exercise_2_12_7 (s : ℕ → ℝ) :
    (CauchySeq s → CauchySeq (fun n => |s n|)) ∧
    ((∃ l, Tendsto s atTop (𝓝 l)) → ∃ a, Tendsto (fun n => |s n|) atTop (𝓝 a)) := by
  have direct (h : CauchySeq s) : CauchySeq (fun n => |s n|) := by
    apply (p107_l05 _).mpr
    intro ε he
    obtain ⟨N, hN⟩ := (p107_l05 s).mp h ε he
    exact ⟨N, fun n hn m hm => (abs_abs_sub_abs_le _ _).trans_lt (hN n hn m hm)⟩
  exact ⟨direct, fun h => (theorem_2_41 _).mpr (direct ((theorem_2_41 s).mp h))⟩

abbrev AbsoluteValuesPreserveCauchyAndConvergence := exercise_2_12_7

theorem exercise_2_12_8 (s : ℕ → ℝ) (hs : CauchySeq s) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    CauchySeq (s ∘ φ) := by
  exact hs.comp_tendsto hφ.tendsto_atTop

abbrev CauchySubsequenceDirect := exercise_2_12_8

theorem exercise_2_12_9 (s : ℕ → ℝ) (hb : BddAbove (range s) ∧ BddBelow (range s))
    (hm : Monotone s ∨ Antitone s) : CauchySeq s := by
  apply (p107_l05 _).mpr
  intro ε he
  rcases hm with hm | ha
  · let x := sSup (range s)
    have hx : IsLUB (range s) x := isLUB_csSup (range_nonempty _) hb.1
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (lt_isLUB_iff hx).mp (sub_lt_self x he)
    refine ⟨N, fun n hn m hm' => abs_lt.mpr ?_⟩
    constructor <;> linarith [hm hn, hm hm', hx.1 (mem_range_self n), hx.1 (mem_range_self m)]
  · let y := sInf (range s)
    have hy : IsGLB (range s) y := isGLB_csInf (range_nonempty _) hb.2
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (isGLB_lt_iff hy).mp (lt_add_of_pos_right y he)
    refine ⟨N, fun n hn m hm' => abs_lt.mpr ?_⟩
    constructor <;> linarith [ha hn, ha hm', hy.1 (mem_range_self n), hy.1 (mem_range_self m)]

abbrev BoundedMonotonicCauchyDirect := exercise_2_12_9

theorem note_2_12_10_counterexample :
    ¬ ∃ r : ℝ, 1 * r = -1 / 2 ∧ (-1 / 8) * r = 1 / 6 := by
  rintro ⟨r, h₁, h₂⟩
  linarith

abbrev PrintedAverageRatioMismatch := note_2_12_10_counterexample

theorem note_2_12_10_corrected :
    (∀ n : ℕ, successiveAverages 1 2 n =
      1 + ∑ k ∈ Finset.range n, (-1 / 2 : ℝ) ^ k) ∧
    Tendsto (fun n : ℕ => 1 + ∑ k ∈ Finset.range n, (-1 / 2 : ℝ) ^ k) atTop (𝓝 (5 / 3)) := by
  constructor
  · intro n
    induction n with
    | zero => simp [successiveAverages]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [p108_l15 n]
  · have hg := (hasSum_geometric_of_abs_lt_one (by norm_num : |(-1 / 2 : ℝ)| < 1)).tendsto_sum_nat
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add hg
    rw [show (1 : ℝ) + (1 - -1 / 2)⁻¹ = 5 / 3 by norm_num] at ht
    exact ht

abbrev AveragesAsCorrectedGeometricPartialSums := note_2_12_10_corrected

theorem exercise_2_12_10 : Tendsto (successiveAverages 1 2) atTop (𝓝 (5 / 3)) := by
  rw [funext note_2_12_10_corrected.1]
  exact note_2_12_10_corrected.2

abbrev LimitOfAveragesStartingOneTwo := exercise_2_12_10

end Bruckner.ElementaryRealAnalysis.Chapter02
