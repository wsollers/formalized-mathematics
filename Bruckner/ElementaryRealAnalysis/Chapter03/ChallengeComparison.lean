import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exercises 3.12.1–4. Index zero represents the first term. For condensation
the sampling positions `m j` are positive, so the corresponding index is `m j - 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology
noncomputable section

namespace ChallengeComparison

theorem nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (∃ x, OrderedSum a x) ↔ Summable a := by
  exact Criteria.nonneg ha

theorem squares : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (by norm_num : 1 < (2 : ℕ)))
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem cutoff {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    a / (1 + t * a) ≤ 1 / t := by
  rw [div_le_div_iff₀ (by positivity : 0 < 1 + t * a) ht]
  linarith

end ChallengeComparison

open ChallengeComparison

theorem exercise_3_12_1_a {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hd : ¬ ∃ x, OrderedSum a x) :
    ¬ ∃ x, OrderedSum (fun n => a n / (1 + a n)) x := by
  rintro ⟨x, hx⟩
  have hs := (hasSum_iff_tendsto_nat_of_nonneg
    (f := fun n => a n / (1 + a n)) (fun n => by have := ha n; positivity) x).mpr hx
  apply hd
  apply (ChallengeComparison.nonneg (fun n => (ha n).le)).mpr
  refine Summable.of_norm_bounded_eventually_nat (hs.summable.mul_left 2) ?_
  filter_upwards [(tendsto_order.mp (p149_l27 hx)).2 (1 / 2) (by norm_num)] with n hn
  have hp := ha n
  have hd' : 0 < 1 + a n := by positivity
  have hlt := (div_lt_iff₀ hd').mp hn
  rw [Real.norm_of_nonneg hp.le, ← mul_div_assoc, le_div_iff₀ hd']
  nlinarith [mul_lt_mul_of_pos_left (show a n < 1 by linarith) hp]

abbrev BoundedTransformStillDiverges := @exercise_3_12_1_a

theorem exercise_3_12_1_b :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ (¬ ∃ x, OrderedSum a x) ∧
      ∃ y, OrderedSum (fun n => a n / (1 + (n + 1 : ℝ) * a n)) y) ∧
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ (¬ ∃ x, OrderedSum a x) ∧
      ¬ ∃ y, OrderedSum (fun n => a n / (1 + (n + 1 : ℝ) * a n)) y) := by
  constructor
  · let d (k : ℕ) : ℕ := 2 ^ k - 1
    have dm : StrictMono d := by
      intro i j hij
      have hlt : (2 : ℕ) ^ i < 2 ^ j := pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) hij
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      unfold d
      omega
    let S := Set.range d
    classical
    let a (n : ℕ) : ℝ := if n ∈ S then 1 else 1 / ((n : ℝ) + 1) ^ 2
    let u := S.indicator (fun n => 1 / ((n : ℝ) + 1))
    have ha (n : ℕ) : 0 < a n := by unfold a; split <;> positivity
    have hu : Summable u := by
      have hz (n : ℕ) (hn : n ∉ S) : u n = 0 := Set.indicator_of_notMem hn _
      apply (dm.injective.summable_iff hz).mp
      have he (k : ℕ) : (u ∘ d) k = (1 / 2 : ℝ) ^ k := by
        have hk : (d k : ℝ) + 1 = 2 ^ k := by
          have hdk : d k + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
          exact_mod_cast hdk
        rw [Function.comp_apply, show u (d k) = 1 / ((d k : ℝ) + 1) from
          Set.indicator_of_mem (show d k ∈ S from Set.mem_range_self k) _, hk, div_pow, one_pow]
      rw [funext he]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ⟨a, ha, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have ht := (p149_l27 hx).comp dm.tendsto_atTop
      have he : a ∘ d = fun _ => 1 := funext fun k => if_pos (show d k ∈ S from Set.mem_range_self k)
      rw [he] at ht
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
    · have hb (n : ℕ) : 0 ≤ a n / (1 + (n + 1 : ℝ) * a n) := by have := ha n; positivity
      apply (ChallengeComparison.nonneg hb).mpr
      refine Summable.of_nonneg_of_le hb (fun n => ?_) (hu.add squares)
      change _ ≤ u n + 1 / ((n : ℝ) + 1) ^ 2
      by_cases hn : n ∈ S
      · rw [show u n = 1 / ((n : ℝ) + 1) from Set.indicator_of_mem hn _]
        exact (cutoff (ha n) (by positivity : 0 < (n : ℝ) + 1)).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [show u n = 0 from Set.indicator_of_notMem hn _, zero_add,
          ← show a n = 1 / ((n : ℝ) + 1) ^ 2 from if_neg hn]
        exact div_le_self (ha n).le (le_add_of_nonneg_right (mul_nonneg (by positivity) (ha n).le))
  · refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (p149_l27 hx))
    · rintro ⟨x, hx⟩
      have hs := (hasSum_iff_tendsto_nat_of_nonneg
        (f := fun n => 1 / (1 + (n + 1 : ℝ) * 1)) (fun n => by positivity) x).mpr hx
      apply Real.not_summable_one_div_natCast
      apply (summable_nat_add_iff 2).mp
      refine hs.summable.congr fun n => ?_
      push_cast
      ring_nf

abbrev LinearDenominatorHasBothOutcomes := exercise_3_12_1_b

theorem exercise_3_12_1_c {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    ∃ x, OrderedSum (fun n => a n / (1 + (n + 1 : ℝ) ^ 2 * a n)) x := by
  have h (n : ℕ) : 0 ≤ a n / (1 + (n + 1 : ℝ) ^ 2 * a n) := by have := ha n; positivity
  exact (ChallengeComparison.nonneg h).mpr
    (Summable.of_nonneg_of_le h (fun n => cutoff (ha n) (by positivity)) squares)

abbrev QuadraticDenominatorAlwaysConverges := @exercise_3_12_1_c

theorem exercise_3_12_2 {a b : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, |∑ k ∈ range n, a k| ≤ M)
    (hv : ∃ v, OrderedSum (fun k => |b (k + 1) - b k|) v)
    (hb : Tendsto b atTop (𝓝 0)) :
    ∃ x, OrderedSum (fun k => a k * b k) x := by
  let s (n : ℕ) := ∑ k ∈ range (n + 1), a k
  have hvar := (ChallengeComparison.nonneg (fun k => abs_nonneg (b (k + 1) - b k))).mp hv
  have hs : Summable (fun k => s k * (b k - b (k + 1))) := by
    refine Summable.of_norm_bounded (hvar.mul_left M) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (ha (k + 1)) (abs_nonneg _)
  have he := bdd_le_mul_tendsto_zero' (f := s) M (.of_forall fun n => ha (n + 1)) hb
  have ht := hs.hasSum.tendsto_sum_nat.add he
  rw [add_zero] at ht
  exact ⟨_, (p143_l06 _ _).mpr (ht.congr fun n => (p130_l35 a b n).symm)⟩

abbrev DirichletWithNullBoundedVariation := @exercise_3_12_2

theorem exercise_3_12_4 {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hm : Antitone a)
    (_hz : Tendsto a atTop (𝓝 0)) {m : ℕ → ℕ} (hp : ∀ j, 0 < m j)
    (hi : StrictMono m) {C : ℝ} (hc : 0 < C)
    (hg : ∀ j, (m (j + 2) : ℝ) - m (j + 1) ≤ C * (m (j + 1) - (m j : ℝ))) :
    (∃ x, OrderedSum a x) ↔
      ∃ y, OrderedSum (fun j => ((m (j + 1) : ℝ) - m j) * a (m j - 1)) y := by
  obtain ⟨K, hK⟩ := exists_nat_gt C
  have hk : K ≠ 0 := (Nat.cast_pos.mp (hc.trans hK)).ne'
  have hd : SuccDiffBounded K m := by
    intro j
    rw [nsmul_eq_mul, Nat.cast_id]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sub (hi.monotone (Nat.le_succ (j + 1))), Nat.cast_mul,
      Nat.cast_sub (hi.monotone (Nat.le_succ j))]
    exact (hg j).trans (mul_le_mul_of_nonneg_right hK.le
      (sub_nonneg.mpr (Nat.cast_le.mpr (hi.monotone (Nat.le_succ j)))))
  let f := fun n => a (n - 1)
  have hf : ∀ n, 0 ≤ f n := fun _ => ha _
  have ht := summable_schlomilch_iff_of_nonneg hf
    (fun _ _ _ h => hm (Nat.sub_le_sub_right h 1)) hp hi hk hd
  have hfa : Summable f ↔ Summable a := by
    rw [← summable_nat_add_iff 1]
    simp only [f, Nat.add_sub_cancel]
  have hn (j : ℕ) : 0 ≤ ((m (j + 1) : ℝ) - m j) * a (m j - 1) :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hi.monotone (Nat.le_succ j)))) (ha _)
  rw [ChallengeComparison.nonneg ha, ChallengeComparison.nonneg hn]
  exact (ht.trans hfa).symm

abbrev GeneralCondensationWithBoundedGapRatios := @exercise_3_12_4

theorem exercise_3_12_3 {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hm : Antitone a)
    (hz : Tendsto a atTop (𝓝 0)) :
    (∃ x, OrderedSum a x) ↔
      ∃ y, OrderedSum (fun j => (2 * ((j : ℝ) + 1) + 1) * a ((j + 1) ^ 2 - 1)) y := by
  let m (j : ℕ) := (j + 1) ^ 2
  have hp (j : ℕ) : 0 < m j := by unfold m; positivity
  have hi : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide : 2 ≠ 0)
  have he (j : ℕ) : (m (j + 1) : ℝ) - m j = 2 * ((j : ℝ) + 1) + 1 := by
    unfold m
    push_cast
    ring
  have hg (j : ℕ) : (m (j + 2) : ℝ) - m (j + 1) ≤ 2 * (m (j + 1) - (m j : ℝ)) := by
    rw [he (j + 1), he j]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  simpa only [he] using exercise_3_12_4 ha hm hz hp hi (by norm_num : (0 : ℝ) < 2) hg

abbrev CondensationAtSquareIndices := @exercise_3_12_3

end
end Bruckner.ElementaryRealAnalysis.Chapter03
