import Hunter.AnIntroductionToRealAnalysis.Chapter05.Absolute
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Chapter05
open scoped NNReal ENNReal

def definition_6_28 (u : ℕ → ℝ) (s : ℝ) := Tendsto (scalarPrefixes u) atTop (𝓝 s)

abbrev Ordered := definition_6_28
abbrev Converges (u : ℕ → ℝ) := ∃ s, Ordered u s
abbrev p093_l24 (u : ℕ → ℝ) := Converges (fun n => |u n|)
abbrev Absolute := p093_l24

variable {u v : ℕ → ℝ} {s : ℝ}

lemma ordered_of_hasSum (h : HasSum u s) : Ordered u s := h.tendsto_sum_nat

lemma absolute_iff : Absolute u ↔ Summable u := by
  rw [← summable_norm_iff]
  exact exists_congr fun t => by
    simp only [Real.norm_eq_abs]
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun i => abs_nonneg (u i)) t).symm

lemma ordered_zero_head (h : u 0 = 0) :
    Ordered u s ↔ Ordered (fun n => u (n + 1)) s := by
  unfold Ordered definition_6_28 scalarPrefixes
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [Finset.sum_range_succ', h, add_zero]

lemma converges_zero_head (h : u 0 = 0) :
    Converges u ↔ Converges (fun n => u (n + 1)) :=
  exists_congr fun _ => ordered_zero_head h

theorem theorem_6_29 (u : ℕ → ℝ) :
    Converges u ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ m n, N < m → m < n → |∑ k ∈ Finset.Ico m n, u k| < ε := by
  constructor
  · rintro ⟨s, hs⟩ ε he
    change Tendsto (scalarPrefixes u) atTop (𝓝 s) at hs
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq ε he
    refine ⟨N + 1, Nat.succ_pos _, fun m n hm hn => ?_⟩
    rw [Finset.sum_Ico_eq_sub u hn.le, ← Real.dist_eq]
    exact hN n (by omega) m (by omega)
  · intro h
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N, _, hN⟩ := h ε he
    refine ⟨N + 1, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    unfold scalarPrefixes
    rcases lt_trichotomy m n with h | rfl | h
    · rw [abs_sub_comm, ← Finset.sum_Ico_eq_sub _ h.le]
      exact hN m n hm h
    · simpa using he
    · rw [← Finset.sum_Ico_eq_sub _ h.le]
      exact hN n m hn h

abbrev ScalarTailCriterion := theorem_6_29

theorem p094_l03 (h : Absolute u) :
    (∀ m n, |∑ k ∈ Finset.Ico m n, u k| ≤ ∑ k ∈ Finset.Ico m n, |u k|) ∧
    Converges u :=
  ⟨fun _ _ => Finset.abs_sum_le_sum_abs _ _,
    ⟨_, ordered_of_hasSum (absolute_iff.mp h).hasSum⟩⟩

abbrev AbsoluteImpliesOrdered := @p094_l03

theorem theorem_6_30 (h : Converges u) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := h
  change Tendsto (scalarPrefixes u) atTop (𝓝 s) at hs
  simpa only [Function.comp_apply, scalarPrefixes, Finset.sum_range_succ,
    add_sub_cancel_left, sub_self] using (hs.comp (tendsto_add_atTop_nat 1)).sub hs

abbrev NecessaryTermLimit := @theorem_6_30

theorem p094_l25 : Tendsto Chapter01.reciprocal atTop (𝓝 0) ∧
    ¬ Converges Chapter01.reciprocal :=
  ⟨Chapter01.reciprocal_tendsto, fun ⟨s, h⟩ =>
    not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop s h⟩

abbrev TermLimitNotSufficient := p094_l25

theorem theorem_6_31 (hb : ∀ n, |v n| ≤ u n) (h : Converges u) : Absolute v := by
  obtain ⟨s, hs⟩ := h
  have ha : HasSum u s :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => (abs_nonneg _).trans (hb n)) s).mpr hs
  exact absolute_iff.mpr (Summable.of_norm_bounded ha.summable fun i => by
    simpa only [Real.norm_eq_abs] using hb i)

abbrev OrderedComparison := @theorem_6_31

def ratio (u : ℕ → ℝ) (n : ℕ) := ENNReal.ofReal |u (n + 1) / u n|

theorem p094_l78 {q : ℝ} (hq : 0 < q) (hn : ∀ᶠ n in atTop, u n ≠ 0)
    (hr : ∀ᶠ n in atTop, ratio u n < ENNReal.ofReal q) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, |u n| ≤ M * q ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hn.and hr)
  have hp := abs_pos.mpr (hN N le_rfl).1
  refine ⟨|u N| / q ^ N, by positivity, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n h
  induction n, h using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]
  | succ n h ih =>
    have he := (ENNReal.ofReal_lt_ofReal_iff hq).mp (hN n h).2
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr (hN n h).1)] at he
    rw [pow_succ, ← mul_assoc, mul_comm _ q]
    exact he.le.trans (mul_le_mul_of_nonneg_left ih hq.le)

abbrev RatioGeometricUpperBound := @p094_l78

theorem p095_l03 {q : ℝ} (hq : 0 < q) (hn : ∀ᶠ n in atTop, u n ≠ 0)
    (hr : ∀ᶠ n in atTop, ENNReal.ofReal q < ratio u n) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, M * q ^ n ≤ |u n| := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hn.and hr)
  have hp := abs_pos.mpr (hN N le_rfl).1
  refine ⟨|u N| / q ^ N, by positivity, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n h
  induction n, h using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]
  | succ n h ih =>
    have he := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq.le).mp (hN n h).2
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr (hN n h).1)] at he
    rw [pow_succ, ← mul_assoc, mul_comm _ q]
    exact (mul_le_mul_of_nonneg_left ih hq.le).trans he.le

abbrev RatioGeometricLowerBound := @p095_l03

theorem theorem_6_32 {r : ℝ≥0∞} (hn : ∀ᶠ n in atTop, u n ≠ 0)
    (hr : Tendsto (ratio u) atTop (𝓝 r)) :
    (r < 1 → Absolute u) ∧ (1 < r → ¬ Converges u) := by
  constructor
  · intro h
    obtain ⟨q, hl, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hq : 0 < (q : ℝ) := by exact_mod_cast (bot_le.trans_lt hl : (0 : ℝ≥0∞) < q)
    rw [ENNReal.coe_nnreal_eq] at hl
    obtain ⟨M, _, hM⟩ := p094_l78 hq hn (hr.eventually (gt_mem_nhds hl))
    apply absolute_iff.mpr
    exact Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one hq.le (by exact_mod_cast hu)).mul_left M)
      (by simpa only [Real.norm_eq_abs] using hM)
  · intro h hc
    obtain ⟨q, hl, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hq : 1 < (q : ℝ) := by exact_mod_cast hl
    rw [ENNReal.coe_nnreal_eq] at hu
    obtain ⟨M, hp, hM⟩ := p095_l03 (zero_lt_one.trans hq) hn (hr.eventually (lt_mem_nhds hu))
    have ht := (theorem_6_30 hc).abs
    rw [abs_zero] at ht
    obtain ⟨n, h₁, h₂⟩ := (hM.and (ht.eventually (gt_mem_nhds hp))).exists
    exact h₂.not_ge ((le_mul_of_one_le_right hp.le (one_le_pow₀ hq.le)).trans h₁)

abbrev ExtendedRatioTest := @theorem_6_32

end Hunter.AnIntroductionToRealAnalysis.Chapter06
