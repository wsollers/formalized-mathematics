import Bruckner.ElementaryRealAnalysis.Chapter03.InfiniteProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! §3.11. Exercises on zeros, power products and the Cauchy criterion. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset InfiniteProduct
open scoped Topology
noncomputable section

theorem exercise_3_11_1 :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto (ProductPrefix b) atTop (𝓝 0) ∧
      ¬ ∃ p, OrderedProduct b p := by
  refine ⟨fun _ => 1 / 2, fun _ => by norm_num, ?_, ?_⟩
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp [ProductPrefix, p222_l32]
  · rintro ⟨p, hp⟩
    have h : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds (theorem_3_63 hp)
    norm_num at h

abbrev PositiveFactorsWithVanishingPrefixes := exercise_3_11_1

theorem exercise_3_11_2 :
    OrderedProduct (fun k => 1 - 1 / ((k : ℝ) + 1) ^ 2) 0 := by
  let b := fun k : ℕ => 1 - 1 / ((k : ℝ) + 1) ^ 2
  have tail (k : ℕ) : b (1 + k) = 1 - 1 / ((k : ℝ) + 2) ^ 2 := by
    simp only [b, Nat.cast_add, Nat.cast_one]
    ring
  have formula (n : ℕ) : ProductPrefix (fun k => b (1 + k)) n =
      (1 + 1 / ((n : ℝ) + 1)) / 2 := by
    unfold ProductPrefix p222_l32
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [prod_range_succ, ih, tail, Nat.cast_succ]
      field_simp
      ring
  change OrderedProduct b 0
  refine ⟨1, 1 / 2, ?_, by norm_num, ?_, ?_⟩
  · intro k
    rw [tail]
    have h : 1 < ((k : ℝ) + 2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ k by positivity, sq_nonneg (k : ℝ)]
    exact (sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)).ne'
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at h
    exact (h.div_const 2).congr' (Eventually.of_forall fun n => (formula n).symm)
  · norm_num [ProductPrefix, p222_l32, b]

abbrev ReciprocalSquareProductWithFirstZero := exercise_3_11_2

namespace InfiniteProduct

lemma pseries (p : ℝ) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ p) ↔ 1 < p := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ p) 1).trans
      Real.summable_one_div_nat_rpow

lemma dyadic_prefix (y : ℝ) (n : ℕ) :
    ProductPrefix (fun k => 1 + y ^ (2 ^ k : ℕ)) n * (1 - y) =
      1 - y ^ (2 ^ n : ℕ) := by
  unfold ProductPrefix p222_l32
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_right_comm, ih, pow_succ (2 : ℕ), pow_mul]
    ring

end InfiniteProduct

theorem exercise_3_11_4 (p : ℝ) (k : ℕ) :
    ¬ ∃ q, OrderedProduct (fun _ => 1 + 1 / ((k : ℝ) + 1) ^ p) q := by
  rintro ⟨q, h⟩
  have he : 1 + 1 / ((k : ℝ) + 1) ^ p = 1 := tendsto_nhds_unique tendsto_const_nhds
    (theorem_3_63 h)
  have hpos : 0 < 1 / ((k : ℝ) + 1) ^ p := by positivity
  linarith

abbrev FixedIndexPowerProductDiverges := exercise_3_11_4

theorem exercise_3_11_4_corrected (p : ℝ) :
    (∃ q, OrderedProduct (fun k => 1 + 1 / ((k : ℝ) + 1) ^ p) q) ↔ 1 < p := by
  have hp (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) ^ p := by positivity
  rw [theorem_3_64 hp, ordered_nonneg (fun k => (hp k).le), pseries]

abbrev ReciprocalPowerProductThreshold := exercise_3_11_4_corrected

theorem exercise_3_11_5 (x : ℝ) :
    (x ∈ Set.Ioo (-1 : ℝ) 1 →
      OrderedProduct (fun k => 1 + x ^ (2 ^ (k + 1) : ℕ)) (1 / (1 - x ^ 2))) ∧
    (x ∉ Set.Ioo (-1 : ℝ) 1 →
      ¬ ∃ p, OrderedProduct (fun k => 1 + x ^ (2 ^ (k + 1) : ℕ)) p) := by
  have eqn (k : ℕ) : x ^ (2 ^ (k + 1) : ℕ) = (x ^ 2) ^ (2 ^ k : ℕ) := by
    rw [pow_succ' (2 : ℕ), pow_mul]
  simp_rw [eqn]
  constructor
  · rintro ⟨hl, hr⟩
    have hx : x ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]
    have hd : 0 < 1 - x ^ 2 := sub_pos.mpr hx
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x) hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
    refine of_nonzero (fun k => by positivity) (by positivity) ?_
    have h := (hpow.const_sub 1).div_const (1 - x ^ 2)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact (div_eq_iff hd.ne').mpr (dyadic_prefix (x ^ 2) n).symm
  · rintro hx ⟨p, hp⟩
    have hsq : 1 ≤ x ^ 2 := by
      by_contra! h
      exact hx ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩
    have h := ge_of_tendsto' (p225_l22 hp).1 (fun n => one_le_pow₀ hsq (n := 2 ^ n))
    exact not_le_of_gt zero_lt_one h

abbrev DyadicPowerProduct := exercise_3_11_5

namespace InfiniteProduct

lemma log_criterion (b : ℕ → ℝ) :
    (∃ p, OrderedProduct b p) ↔
    (∀ᶠ k in atTop, 0 < b k) ∧ ∃ s, OrderedSum (fun k => Real.log (b k)) s := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(theorem_3_63 hp).eventually_const_lt zero_lt_one, ?_⟩
    obtain ⟨N, t, hb, ht, hl, _⟩ := hp
    apply (theorem_3_11 _ N).mpr
    refine ⟨Real.log t, (hl.log ht).congr' (Eventually.of_forall fun n => ?_)⟩
    exact Real.log_prod (s := range n) (f := fun k => b (N + k)) fun k _ => hb k
  · rintro ⟨hpos, hlog⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
    obtain ⟨t, ht⟩ := (theorem_3_11 _ N).mp hlog
    have hb (k : ℕ) := hN (N + k) (Nat.le_add_right N k)
    refine ⟨ProductPrefix b N * Real.exp t, N, Real.exp t, fun k => (hb k).ne',
      Real.exp_ne_zero _, ?_, rfl⟩
    unfold OrderedSum definition_3_6 at ht
    refine ht.rexp.congr' (Eventually.of_forall fun n => ?_)
    rw [Real.exp_sum]
    exact prod_congr rfl fun k _ => Real.exp_log (hb k)

end InfiniteProduct

theorem exercise_3_11_6 (b : ℕ → ℝ) :
    (∃ p, OrderedProduct b p) ↔ (∀ᶠ k in atTop, 0 < b k) ∧
      CauchySeq (fun n => ∑ k ∈ range n, Real.log (b k)) := by
  rw [log_criterion]
  exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

abbrev LogarithmicCauchyCriterionForProducts := exercise_3_11_6

end

end Bruckner.ElementaryRealAnalysis.Chapter03
