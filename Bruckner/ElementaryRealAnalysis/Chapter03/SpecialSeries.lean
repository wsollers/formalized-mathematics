import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Bruckner.ElementaryRealAnalysis.Chapter03.FiniteBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum

/-! §3.4.2. The index `k` stands for term number `k + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem p145_l37 (a s : ℕ → ℝ) (hs : ∀ n, ∑ k ∈ range (n + 1), a k = s n) :
    a 0 = s 0 ∧ ∀ n, a (n + 1) = s (n + 1) - s n := by
  refine ⟨by simpa using hs 0, fun n => ?_⟩
  rw [← hs (n + 1), sum_range_succ, hs n, add_sub_cancel_left]

abbrev RecoverTermsFromPartialSums := p145_l37

theorem example_3_12 :
    (∀ n : ℕ, ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * (k + 2)) = 1 - 1 / (n + 1 : ℝ)) ∧
    OrderedSum (fun k => 1 / (((k : ℝ) + 1) * (k + 2))) 1 := by
  have h (n : ℕ) :
      ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * (k + 2)) = 1 - 1 / (n + 1 : ℝ) := by
    simpa only [add_assoc, one_add_one_eq_two] using example_3_1 n
  refine ⟨h, ?_⟩
  unfold OrderedSum definition_3_6
  simp only [h]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

abbrev InfiniteSumOfConsecutiveReciprocalProducts := example_3_12

theorem p146_l35 {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), r ^ k = (1 - r ^ (n + 1)) / (1 - r) := by
  exact p130_l07 r hr n

abbrev GeometricPrefixValue := @p146_l35

theorem p146_l47 (r x : ℝ) :
    OrderedSum (fun k => r ^ k) x ↔ |r| < 1 ∧ x = 1 / (1 - r) := by
  have hsum (hr : |r| < 1) : OrderedSum (fun k => r ^ k) (1 / (1 - r)) := by
    rw [one_div]
    exact (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  constructor
  · intro h
    have hr := tendsto_pow_atTop_nhds_zero_iff.mp (p149_l27 h)
    exact ⟨hr, theorem_3_7 h (hsum hr)⟩
  · rintro ⟨hr, rfl⟩
    exact hsum hr

abbrev OrderedGeometricSeries := p146_l47

theorem p146_l38 {r : ℝ} (hr : r ≠ 1) :
    Tendsto (fun n : ℕ => (1 - r ^ (n + 1)) / (1 - r)) atTop (𝓝 (1 / (1 - r))) ↔
      -1 < r ∧ r < 1 := by
  simp_rw [← p146_l35 hr]
  rw [← p143_l06, p146_l47, abs_lt]
  simp

abbrev LimitOfGeometricPrefixes := @p146_l38

theorem p149_l16 (r : ℝ) :
    (∃ x, OrderedSum (fun k => r ^ k) x) ↔ Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) := by
  constructor
  · rintro ⟨x, hx⟩
    exact p149_l27 hx
  · intro h
    exact ⟨_, (p146_l47 _ _).mpr ⟨tendsto_pow_atTop_nhds_zero_iff.mp h, rfl⟩⟩

abbrev GeometricTermTestIsExact := p149_l16

noncomputable abbrev p147_l14 (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

noncomputable abbrev HarmonicTerm := p147_l14

theorem p147_l17 :
    StrictMono (fun n => ∑ k ∈ range n, HarmonicTerm k) ∧
    (∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ ∑ k ∈ range (2 ^ n), HarmonicTerm k) ∧
    Tendsto (fun n => ∑ k ∈ range n, HarmonicTerm k) atTop atTop := by
  have hm : StrictMono (fun n => ∑ k ∈ range n, HarmonicTerm k) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [sum_range_succ]
    exact lt_add_of_pos_right _ (by unfold HarmonicTerm p147_l14; positivity)
  have hd (n : ℕ) : 1 + (n : ℝ) / 2 ≤ ∑ k ∈ range (2 ^ n), HarmonicTerm k := by
    simpa only [p128_l64, HarmonicTerm, p147_l14] using exercise_3_2_14 n
  refine ⟨hm, hd, hm.monotone.tendsto_atTop_atTop fun b => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * b)
  exact ⟨2 ^ n, le_trans (by linarith) (hd n)⟩

abbrev HarmonicSeriesDivergesToInfinity := p147_l17

theorem p149_l25 : Tendsto HarmonicTerm atTop (𝓝 0) ∧ ¬ ∃ x, OrderedSum HarmonicTerm x := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  rintro ⟨x, hx⟩
  unfold OrderedSum definition_3_6 at hx
  obtain ⟨n, hn, hn'⟩ :=
    ((p147_l17.2.2.eventually (eventually_ge_atTop (x + 1))).and
      (hx.eventually (gt_mem_nhds (show x < x + 1 by linarith)))).exists
  exact (not_lt.mpr hn) hn'

abbrev VanishingTermsDoNotSuffice := p149_l25

noncomputable abbrev p147_l32 (k : ℕ) : ℝ := (-1 : ℝ) ^ k * HarmonicTerm k

noncomputable abbrev AlternatingHarmonicTerm := p147_l32

private theorem harmonicStrictAnti : StrictAnti HarmonicTerm := by
  intro i j h
  exact one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < i + 1)
    (by exact_mod_cast Nat.add_lt_add_right h 1)

theorem p147_l33 (n : ℕ) :
    (∑ k ∈ range (n + 1), AlternatingHarmonicTerm k) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    ¬Monotone (fun j => ∑ k ∈ range j, AlternatingHarmonicTerm k) := by
  constructor
  · simpa only [AlternatingHarmonicTerm, p147_l32, HarmonicTerm, p147_l14,
      ← mul_div_assoc, mul_one] using exercise_3_2_13 n
  · intro h
    have := h (show 1 ≤ (2 : ℕ) by decide)
    norm_num [sum_range_succ, AlternatingHarmonicTerm, p147_l32, HarmonicTerm, p147_l14] at this

abbrev AlternatingHarmonicBoundsAndDecrease := p147_l33

theorem p147_l35 :
    (∀ n : ℕ, (∑ k ∈ range n, (-1 : ℝ) ^ k) ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ ∃ x, OrderedSum (fun k => (-1 : ℝ) ^ k) x := by
  constructor
  · intro n
    rw [geom_sum_eq (by norm_num : (-1 : ℝ) ≠ 1)]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h, Set.mem_Icc]
  · rintro ⟨x, hx⟩
    have := ((p146_l47 _ _).mp hx).1
    norm_num at this

abbrev BoundedPrefixesNeedNotConverge := p147_l35

theorem p147_l37 :
    let s := fun n => ∑ k ∈ range n, AlternatingHarmonicTerm k
    s 2 = 1 / 2 ∧ s 1 = 1 ∧ StrictMono (fun n => s (2 * n)) ∧
      StrictAnti (fun n => s (2 * n + 1)) ∧ ∀ i j, s (2 * i) < s (2 * j + 1) := by
  let s := fun n => ∑ k ∈ range n, AlternatingHarmonicTerm k
  have he (n : ℕ) : s (2 * n + 1) = s (2 * n) + HarmonicTerm (2 * n) := by
    simp [s, sum_range_succ, AlternatingHarmonicTerm, p147_l32]
  have ho (n : ℕ) : s (2 * (n + 1)) = s (2 * n + 1) - HarmonicTerm (2 * n + 1) := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [s, sum_range_succ _ (2 * n + 1), AlternatingHarmonicTerm, p147_l32]
    simp [pow_succ, sub_eq_add_neg]
  have hm : StrictMono (fun n => s (2 * n)) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [ho, he]
    linarith [harmonicStrictAnti (show 2 * n < 2 * n + 1 by omega)]
  have ha : StrictAnti (fun n => s (2 * n + 1)) := by
    refine strictAnti_nat_of_succ_lt fun n => ?_
    rw [he (n + 1), ho]
    linarith [harmonicStrictAnti (show 2 * n + 1 < 2 * (n + 1) by omega)]
  refine ⟨?_, ?_, hm, ha, fun i j => ?_⟩
  · norm_num [sum_range_succ, AlternatingHarmonicTerm, p147_l32, HarmonicTerm, p147_l14]
  · norm_num [sum_range_succ, AlternatingHarmonicTerm, p147_l32, HarmonicTerm, p147_l14]
  · refine lt_of_le_of_lt (hm.monotone (le_max_left i j)) ?_
    refine lt_of_lt_of_le ?_ (ha.antitone (le_max_right i j))
    rw [he]
    exact lt_add_of_pos_right _ (by unfold HarmonicTerm p147_l14; positivity)

abbrev AlternatingHarmonicInterlacing := p147_l37

theorem p148_l04 :
    let s := fun n => ∑ k ∈ range n, AlternatingHarmonicTerm k
    ∃ x ∈ Set.Ioo (1 / 2 : ℝ) 1, OrderedSum AlternatingHarmonicTerm x ∧
      Tendsto (fun n => s (2 * (n + 1))) atTop (𝓝 x) ∧
      Tendsto (fun n => s (2 * n + 1)) atTop (𝓝 x) ∧
      (∀ n : ℕ, s (2 * (n + 1)) - s (2 * n + 1) = -1 / (2 * (n + 1 : ℝ))) ∧
      Tendsto (fun n => s (2 * (n + 1)) - s (2 * n + 1)) atTop (𝓝 0) := by
  obtain ⟨x, hx⟩ := harmonicStrictAnti.antitone.tendsto_alternating_series_of_tendsto_zero
    p149_l25.1
  have he := hx.comp (show Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop from
    tendsto_atTop_mono (fun n => show n ≤ 2 * (n + 1) by omega) tendsto_id)
  have ho := hx.comp (show Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop from
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id)
  obtain ⟨h₂, h₁, hm, ha, _⟩ := p147_l37
  refine ⟨x, ⟨?_, ?_⟩, hx, he, ho, ?_, ?_⟩
  · rw [← h₂]
    exact (hm (show 1 < (2 : ℕ) by decide)).trans_le
      (harmonicStrictAnti.antitone.alternating_series_le_tendsto hx 2)
  · rw [← h₁]
    exact (harmonicStrictAnti.antitone.tendsto_le_alternating_series hx 1).trans_lt
      (ha (show 0 < (1 : ℕ) by decide))
  · intro n
    dsimp only
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, add_sub_cancel_left]
    simp [AlternatingHarmonicTerm, p147_l32, HarmonicTerm, p147_l14, pow_succ, div_eq_mul_inv,
      show 2 * (n : ℝ) + 1 + 1 = 2 * (n + 1) by ring]
  · simpa only [Function.comp_def, sub_self] using he.sub ho

abbrev AlternatingHarmonicSeriesConverges := p148_l04

end Bruckner.ElementaryRealAnalysis.Chapter03
