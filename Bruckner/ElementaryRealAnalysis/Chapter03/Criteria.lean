import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §3.5. A finite block includes both endpoints. The index of the first term is zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem p154_l26 (a : ℕ → ℝ) :
    ((∀ k, 0 ≤ a k) → Monotone (fun n => ∑ k ∈ range n, a k)) ∧
    ((∀ k, 0 < a k) → StrictMono (fun n => ∑ k ∈ range n, a k)) := by
  constructor
  · intro h
    apply monotone_nat_of_le_succ
    intro n
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (h n)
  · intro h
    apply strictMono_nat_of_lt_succ
    intro n
    rw [sum_range_succ]
    exact lt_add_of_pos_right _ (h n)

abbrev MonotonicityOfPrefixes := p154_l26

theorem p154_l29 (u : ℕ → ℝ) (h : Monotone u ∨ Antitone u) :
    (∃ x, Tendsto u atTop (𝓝 x)) ↔ BddAbove (Set.range u) ∧ BddBelow (Set.range u) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨hx.bddAbove_range, hx.bddBelow_range⟩
  · rintro ⟨hi, lo⟩
    rcases h with h | h
    · exact ⟨_, tendsto_atTop_ciSup h hi⟩
    · exact ⟨_, tendsto_atTop_ciInf h lo⟩

abbrev BoundedMonotoneSequenceCriterion := p154_l29

theorem p154_l31 {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    (∃ x, OrderedSum a x) ↔ ∃ M : ℝ, ∀ n, ∑ k ∈ range n, a k ≤ M := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨M, hM⟩ := (Filter.Tendsto.bddAbove_range hx)
    exact ⟨M, fun n => hM (Set.mem_range_self n)⟩
  · rintro ⟨M, hM⟩
    refine ⟨_, tendsto_atTop_ciSup ((p154_l26 a).1 ha) ⟨M, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact hM n

abbrev BoundedNonnegativeSeriesCriterion := @p154_l31

namespace Criteria

theorem nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    (∃ x, OrderedSum a x) ↔ Summable a := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (hasSum_iff_tendsto_nat_of_nonneg ha x).2 hx⟩
  · exact fun h => ⟨_, h.hasSum.tendsto_sum_nat⟩

end Criteria

theorem p155_l15 :
    (∀ n, |∑ k ∈ range n, (-1 : ℝ) ^ k| ≤ 1) ∧
    ¬ ∃ x, OrderedSum (fun k => (-1 : ℝ) ^ k) x := by
  refine ⟨fun n => ?_, p147_l35.2⟩
  rw [abs_of_nonneg (p147_l35.1 n).1]
  exact (p147_l35.1 n).2

abbrev BoundedOscillatingPrefixesDiverge := p155_l15

theorem p155_l20 (u : ℕ → ℝ) :
    (∃ x, Tendsto u atTop (𝓝 x)) ↔ CauchySeq u := by
  exact ⟨fun ⟨_, h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

abbrev RealSequenceCauchyCriterionForSeries := p155_l20

abbrev definition_3_13 (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m > n, |∑ k ∈ Ico n (m + 1), a k| < ε

abbrev SeriesCauchyCriterion := definition_3_13

/-- The printed test omits singleton blocks. Compare each of two prefixes with
one further prefix so that neither of the two intervening blocks is a singleton. -/
theorem p156_l29 (a : ℕ → ℝ) :
    (∃ x, OrderedSum a x) ↔ SeriesCauchyCriterion a := by
  let s := fun n => ∑ k ∈ range n, a k
  have block {n m : ℕ} (h : n < m) :
      |∑ k ∈ Ico n (m + 1), a k| = dist (s (m + 1)) (s n) := by
    rw [sum_Ico_eq_sub a (show n ≤ m + 1 by omega), Real.dist_eq]
  constructor
  · rintro ⟨x, hx⟩ ε hε
    have hc : CauchySeq s := Filter.Tendsto.cauchySeq hx
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [block hm]
    exact hN _ (by omega) _ hn
  · intro h
    change ∃ x, Tendsto s atTop (𝓝 x)
    apply (p155_l20 s).mpr
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    let j := n + m + 1
    have hn' := hN n hn j (by dsimp [j]; omega)
    have hm' := hN m hm j (by dsimp [j]; omega)
    rw [block (show n < j by dsimp [j]; omega), dist_comm] at hn'
    rw [block (show m < j by dsimp [j]; omega)] at hm'
    exact (dist_triangle _ (s (j + 1)) _).trans_lt
      ((add_lt_add hn' hm').trans_eq (add_halves ε))

abbrev OrderedConvergenceIffCauchyBlocks := p156_l29

theorem p156_l39 {a : ℕ → ℝ} {x : ℝ} (hx : OrderedSum a x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y, OrderedSum (fun k => a (n + k)) y ∧ |y| < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
  refine ⟨N, fun n hn => ⟨_, (p145_l26 a n x).mp hx, ?_⟩⟩
  rw [abs_sub_comm, ← Real.dist_eq]
  exact hN n hn

abbrev OrderedRemaindersBecomeSmall := @p156_l39

theorem p157_l09 {a : ℕ → ℝ} (hp : ∃ i, 0 < a i) (hn : ∃ j, a j < 0) :
    (¬ Monotone (fun n => ∑ k ∈ range n, a k)) ∧
      ¬ Antitone (fun n => ∑ k ∈ range n, a k) := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hn
  constructor
  · intro h
    have he := h (Nat.le_succ j)
    dsimp only at he
    rw [sum_range_succ] at he
    exact (add_lt_of_neg_right _ hj).not_ge he
  · intro h
    have he := h (Nat.le_succ i)
    dsimp only at he
    rw [sum_range_succ] at he
    exact (lt_add_of_pos_right _ hi).not_ge he

abbrev OppositeSignsBreakPrefixMonotonicity := @p157_l09

theorem theorem_3_14 {a : ℕ → ℝ} (h : ∃ x, OrderedSum (fun k => |a k|) x) :
    ∃ x, OrderedSum a x := by
  apply (p156_l29 a).mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (p156_l29 _).mp h ε hε
  exact ⟨N, fun n hn m hm => (abs_sum_le_sum_abs a _).trans_lt
    ((le_abs_self _).trans_lt (hN n hn m hm))⟩

abbrev AbsoluteConvergenceImpliesOrderedConvergence := @theorem_3_14

theorem p158_l07 :
    ∃ a : ℕ → ℝ, OrderedSum a (-1) ∧ OrderedSum (fun k => |a k|) 1 := by
  refine ⟨fun k => if k = 0 then -1 else 0, ?_, ?_⟩
  · apply (p143_l06 _ _).mpr
    simpa [sum_ite_eq'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1)))
  · apply (p143_l06 _ _).mpr
    have he (k : ℕ) : |if k = 0 then (-1 : ℝ) else 0| = if k = 0 then 1 else 0 := by
      split <;> norm_num
    simpa [he, sum_ite_eq'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

abbrev AbsoluteValuesCanChangeSum := p158_l07

abbrev definition_3_15 (a : ℕ → ℝ) : Prop := ∃ x, OrderedSum (fun k => |a k|) x

abbrev AbsolutelyConvergent := definition_3_15

theorem definition_3_15_iff (a : ℕ → ℝ) : AbsolutelyConvergent a ↔ Summable a := by
  exact (Criteria.nonneg (fun k => abs_nonneg (a k))).trans summable_abs_iff

abbrev AbsoluteConvergenceIffSummable := definition_3_15_iff

abbrev definition_3_16 (a : ℕ → ℝ) : Prop :=
  (∃ x, OrderedSum a x) ∧ ¬ AbsolutelyConvergent a

abbrev NonabsolutelyConvergent := definition_3_16

theorem example_3_17_geometric (r : ℝ) :
    (|r| < 1 → AbsolutelyConvergent (fun k => r ^ k)) ∧
    (1 ≤ |r| → ¬ ∃ x, OrderedSum (fun k => r ^ k) x) := by
  constructor
  · exact fun h => (definition_3_15_iff _).mpr (summable_geometric_of_abs_lt_one h)
  · rintro h ⟨x, hx⟩
    exact h.not_gt (tendsto_pow_atTop_nhds_zero_iff.mp (p149_l27 hx))

abbrev GeometricAbsoluteConvergenceDichotomy := example_3_17_geometric

theorem exercise_3_5_6 {r : ℝ} (hr : |r| < 1) :
    ∃ x, OrderedSum (fun k => r ^ (k + 1)) x := by
  apply (p156_l29 _).mpr
  intro ε hε
  have hz : Tendsto (fun n : ℕ => |r| ^ n / (1 - |r|)) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).div_const (1 - |r|)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn m _ => ?_⟩
  calc
    _ ≤ ∑ k ∈ Ico n (m + 1), |r ^ (k + 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico n (m + 1), |r| ^ k := by
      apply sum_le_sum
      intro k _
      rw [abs_pow, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hr.le
    _ ≤ |r| ^ n / (1 - |r|) := geom_sum_Ico_le_of_lt_one (abs_nonneg r) hr
    _ < ε := hN n hn

abbrev GeometricSeriesByCauchyBlocks := @exercise_3_5_6

theorem exercise_3_5_7 : ¬ ∃ x, OrderedSum (fun k => 1 / ((k : ℝ) + 1)) x := by
  intro h
  obtain ⟨N, hN⟩ := (p156_l29 _).mp h (1 / 2) (by norm_num)
  let n := N + 2
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hsmall := hN n (by dsimp [n]; omega) (2 * n - 1) (by dsimp [n]; omega)
  rw [show 2 * n - 1 + 1 = 2 * n by dsimp [n]; omega] at hsmall
  apply hsmall.not_ge
  calc
    (1 / 2 : ℝ) = ∑ _k ∈ Ico n (2 * n), 1 / (2 * (n : ℝ)) := by
      rw [sum_const, Nat.card_Ico, show 2 * n - n = n by omega, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ k ∈ Ico n (2 * n), 1 / ((k : ℝ) + 1) := by
      apply sum_le_sum
      intro k hk
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show k + 1 ≤ 2 * n from (mem_Ico.mp hk).2)
    _ ≤ _ := le_abs_self _

abbrev HarmonicDivergenceByCauchyBlocks := exercise_3_5_7

namespace Criteria

theorem alternating {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hm : Antitone u)
    (hz : Tendsto u atTop (𝓝 0)) (hd : ¬ ∃ x, OrderedSum u x) :
    NonabsolutelyConvergent (fun k => (-1 : ℝ) ^ k * u k) := by
  refine ⟨hm.tendsto_alternating_series_of_tendsto_zero hz, ?_⟩
  unfold AbsolutelyConvergent definition_3_15
  simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, fun k => abs_of_nonneg (hu k)]
    using hd

end Criteria

theorem example_3_17_harmonic :
    NonabsolutelyConvergent (fun k => (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1))) := by
  refine Criteria.alternating (fun k => by positivity) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat exercise_3_5_7
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show i + 1 ≤ j + 1 by omega))

abbrev AlternatingHarmonicNonabsoluteConvergence := example_3_17_harmonic

theorem p157_l23 :
    (∃ a : ℕ → ℝ, NonabsolutelyConvergent a) ∧
    (∃ b : ℕ → ℝ, (¬ AbsolutelyConvergent b) ∧ ¬ ∃ x, OrderedSum b x) := by
  exact ⟨⟨_, example_3_17_harmonic⟩, ⟨_, fun h => exercise_3_5_7 (theorem_3_14 h),
    exercise_3_5_7⟩⟩

abbrev DivergentAbsoluteValuesDoNotDecide := p157_l23

end Bruckner.ElementaryRealAnalysis.Chapter03
