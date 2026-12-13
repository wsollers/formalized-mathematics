import Bruckner.ElementaryRealAnalysis.Chapter02.UpperLowerArithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # §2.13 · Computing and prescribing extreme limits (PDF 115) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology Set ExtremeLimits Real
noncomputable section

private theorem amplified (x : ℕ → ℝ)
    (hpos : ∃ᶠ n in atTop, x n = 1) (hneg : ∃ᶠ n in atTop, x n = -1) :
    seqUpper (fun n => ((n : ℝ) + 1) * x n) = ⊤ ∧
    seqLower (fun n => ((n : ℝ) + 1) * x n) = ⊥ := by
  rw [p111_l09, p111_l16]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn, hn'⟩ := (hpos.and_eventually
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b))).exists
    have h : ((n : ℝ) + 1) * x n ≤ b := hb ⟨n, rfl⟩
    rw [hn, mul_one] at h
    linarith
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn, hn'⟩ := (hneg.and_eventually
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-b)))).exists
    have h : b ≤ ((n : ℝ) + 1) * x n := hb ⟨n, rfl⟩
    rw [hn, mul_neg_one] at h
    linarith

private theorem alternating_signs :
    (∃ᶠ n : ℕ in atTop, (-1 : ℝ) ^ (n + 1) = 1) ∧
    (∃ᶠ n : ℕ in atTop, (-1 : ℝ) ^ (n + 1) = -1) := by
  constructor
  · exact Nat.frequently_odd.mono fun n hn => by rw [pow_succ, hn.neg_one_pow]; norm_num
  · exact Nat.frequently_even.mono fun n hn => by rw [pow_succ, hn.neg_one_pow, one_mul]

theorem exercise_2_13_2_a :
    seqUpper (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) = ⊤ ∧
    seqLower (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) = ⊥ := by
  simpa only [mul_comm] using
    amplified (fun n => (-1 : ℝ) ^ (n + 1)) alternating_signs.1 alternating_signs.2

abbrev AlternatingIntegersExtremeLimits := exercise_2_13_2_a

abbrev eighthSine (n : ℕ) : ℝ := sin (((n : ℝ) + 1) * π / 8)

private theorem sine_extremes :
    (∃ᶠ n in atTop, eighthSine n = 1) ∧ (∃ᶠ n in atTop, eighthSine n = -1) := by
  constructor
  · apply frequently_atTop.mpr
    intro n
    refine ⟨16 * n + 3, by omega, ?_⟩
    unfold eighthSine
    push_cast
    rw [show (16 * (n : ℝ) + 3 + 1) * π / 8 = π / 2 + n * (2 * π) by ring,
      sin_add_nat_mul_two_pi, sin_pi_div_two]
  · apply frequently_atTop.mpr
    intro n
    refine ⟨16 * n + 11, by omega, ?_⟩
    unfold eighthSine
    push_cast
    rw [show (16 * (n : ℝ) + 11 + 1) * π / 8 = π / 2 + π + n * (2 * π) by ring,
      sin_add_nat_mul_two_pi, sin_add_pi, sin_pi_div_two]

theorem exercise_2_13_2_b :
    seqUpper eighthSine = 1 ∧ seqLower eighthSine = -1 := by
  exact attained (x := eighthSine) (a := -1) (b := 1)
    (fun _ => ⟨neg_one_le_sin _, sin_le_one _⟩) sine_extremes.2 sine_extremes.1

abbrev SinePiOverEightExtremeLimits := exercise_2_13_2_b

theorem exercise_2_13_2_c :
    seqUpper (fun n => ((n : ℝ) + 1) * eighthSine n) = ⊤ ∧
    seqLower (fun n => ((n : ℝ) + 1) * eighthSine n) = ⊥ := by
  exact amplified eighthSine sine_extremes.1 sine_extremes.2

abbrev GrowingSineExtremeLimits := exercise_2_13_2_c

theorem exercise_2_13_2_d :
    seqUpper (fun n => ((n : ℝ) + 1 + 1) * eighthSine n / (n + 1 : ℝ)) = 1 ∧
    seqLower (fun n => ((n : ℝ) + 1 + 1) * eighthSine n / (n + 1 : ℝ)) = -1 := by
  let w := fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)
  let x := fun n : ℕ => ((n : ℝ) + 1 + 1) * eighthSine n / (n + 1 : ℝ)
  have hw : Tendsto w atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw1 (n : ℕ) : 1 ≤ w n := by unfold w; exact le_add_of_nonneg_right (by positivity)
  have hx (n : ℕ) : x n = w n * eighthSine n := by
    unfold x w
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hle : ∀ᶠ n in atTop, x n ≤ w n := Eventually.of_forall fun n => by
    rw [hx]
    exact mul_le_of_le_one_right (zero_le_one.trans (hw1 n)) (sin_le_one _)
  have hge : ∀ᶠ n in atTop, -w n ≤ x n := Eventually.of_forall fun n => by
    rw [hx, ← mul_neg_one]
    exact mul_le_mul_of_nonneg_left (neg_one_le_sin _) (zero_le_one.trans (hw1 n))
  change seqUpper x = ((1 : ℝ) : EReal) ∧ seqLower x = ((-1 : ℝ) : EReal)
  refine ⟨le_antisymm ((exercise_2_13_5 x w hle).1.trans ((theorem_2_48 _ _).mp hw).1.le)
    (le_upper ?_), le_antisymm (lower_le ?_) ?_⟩
  · exact sine_extremes.1.mono fun n hn => by rw [hx, hn, mul_one]; exact hw1 n
  · exact sine_extremes.2.mono fun n hn => by rw [hx, hn, mul_neg_one]; exact neg_le_neg (hw1 n)
  · exact ((theorem_2_48 _ _).mp hw.neg).2.ge.trans
      (exercise_2_13_5 (fun n => -w n) x hge).2

abbrev ScaledSineExtremeLimits := exercise_2_13_2_d

theorem exercise_2_13_2_e :
    seqUpper (fun n => 1 + (-1 : ℝ) ^ (n + 1)) = ((2 : ℝ) : EReal) ∧
    seqLower (fun n => 1 + (-1 : ℝ) ^ (n + 1)) = 0 := by
  refine attained (a := 0) (b := 2) (x := fun n => 1 + (-1 : ℝ) ^ (n + 1)) ?_ ?_ ?_
  · intro n
    rcases Nat.even_or_odd (n + 1) with hn | hn <;> rw [hn.neg_one_pow] <;> norm_num
  · exact alternating_signs.2.mono fun _ hn => by rw [hn]; norm_num
  · exact alternating_signs.1.mono fun _ hn => by rw [hn]; norm_num

abbrev ShiftedAlternatingSignsExtremeLimits := exercise_2_13_2_e

theorem exercise_2_13_2_f (q : ℕ → ℚ) (hq : range q = Ioo 0 1) :
    seqUpper (fun n => (q n : ℝ)) = 1 ∧ seqLower (fun n => (q n : ℝ)) = 0 := by
  let x := fun n => (q n : ℝ)
  have hx (n : ℕ) : 0 < x n ∧ x n < 1 := by
    have hn : q n ∈ Ioo (0 : ℚ) 1 := hq ▸ mem_range_self (f := q) n
    unfold x
    exact_mod_cast (show 0 < q n ∧ q n < 1 from hn)
  have hu := upper_le (x := x) (r := 1) (Eventually.of_forall fun n => (hx n).2.le)
  have hl := le_lower (x := x) (r := 0) (Eventually.of_forall fun n => (hx n).1.le)
  change seqUpper x = ((1 : ℝ) : EReal) ∧ seqLower x = ((0 : ℝ) : EReal)
  refine ⟨le_antisymm hu ?_, le_antisymm ?_ hl⟩
  · by_contra! h
    obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real h
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp ha')
    have hr0 : 0 < r := by
      have : 0 < (r : ℝ) := (EReal.coe_lt_coe_iff.mp
        ((hl.trans (theorem_2_46 x)).trans_lt ha)).trans hr
      exact_mod_cast this
    have hr1 : r < 1 := by exact_mod_cast hr'
    have hs : Ioo r 1 ⊆ range q := by rw [hq]; exact Ioo_subset_Ioo hr0.le le_rfl
    have hf : ∃ᶠ n in atTop, q n ∈ Ioo r 1 :=
      Nat.frequently_atTop_iff_infinite.mpr ((Ioo_infinite hr1).preimage hs)
    obtain ⟨n, hn, hn'⟩ := (hf.and_eventually (below ha)).exists
    exact hn'.not_ge (hr.trans (show (r : ℝ) < x n by unfold x; exact_mod_cast hn.1)).le
  · by_contra! h
    obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real h
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp ha)
    have hr0 : 0 < r := by exact_mod_cast hr
    have hr1 : r < 1 := by
      have : (r : ℝ) < 1 := hr'.trans (EReal.coe_lt_coe_iff.mp
        (ha'.trans_le ((theorem_2_46 x).trans hu)))
      exact_mod_cast this
    have hs : Ioo 0 r ⊆ range q := by rw [hq]; exact Ioo_subset_Ioo le_rfl hr1.le
    have hf : ∃ᶠ n in atTop, q n ∈ Ioo 0 r :=
      Nat.frequently_atTop_iff_infinite.mpr ((Ioo_infinite hr0).preimage hs)
    obtain ⟨n, hn, hn'⟩ := (hf.and_eventually (above ha')).exists
    exact hn'.not_ge ((show x n < (r : ℝ) by unfold x; exact_mod_cast hn.2).trans hr').le

abbrev RationalEnumerationExtremeLimits := exercise_2_13_2_f

private theorem rational_approximation (t : EReal) :
    ∃ q : ℕ → ℚ, Tendsto (fun n => ((q n : ℝ) : EReal)) atTop (𝓝 t) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (EReal.denseRange_ratCast t)
  change ∀ n, ∃ q : ℚ, ((q : ℝ) : EReal) = u n at hu
  choose q hq using hu
  exact ⟨q, ht.congr' (Eventually.of_forall fun n => (hq n).symm)⟩

private theorem prescribe_extremes (a b : EReal) (hab : a ≤ b) :
    ∃ q : ℕ → ℚ, seqUpper (fun n => (q n : ℝ)) = b ∧ seqLower (fun n => (q n : ℝ)) = a := by
  obtain ⟨u, hu⟩ := rational_approximation a
  obtain ⟨v, hv⟩ := rational_approximation b
  let q := fun n => if Even n then u n else v n
  refine ⟨q, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    apply hr'.not_ge
    apply upper_le
    filter_upwards [hu.eventually (gt_mem_nhds (hab.trans_lt hr)),
      hv.eventually (gt_mem_nhds hr)] with n hun hvn
    by_cases hn : Even n
    · simpa only [q, if_pos hn] using (EReal.coe_lt_coe_iff.mp hun).le
    · simpa only [q, if_neg hn] using (EReal.coe_lt_coe_iff.mp hvn).le
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    obtain ⟨n, hn, hn', hn''⟩ := (Nat.frequently_odd.and_eventually
      ((below hr).and (hv.eventually (lt_mem_nhds hr')))).exists
    have he : q n = v n := if_neg (Nat.not_even_iff_odd.mpr hn)
    exact (EReal.coe_lt_coe_iff.mp hn'').not_ge (by simpa only [he] using hn'.le)
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    obtain ⟨n, hn, hn', hn''⟩ := (Nat.frequently_even.and_eventually
      ((above hr').and (hu.eventually (gt_mem_nhds hr)))).exists
    have he : q n = u n := if_pos hn
    exact (EReal.coe_lt_coe_iff.mp hn'').not_ge (by simpa only [he] using hn'.le)
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    apply hr.not_ge
    apply le_lower
    filter_upwards [hu.eventually (lt_mem_nhds hr'),
      hv.eventually (lt_mem_nhds (hr'.trans_le hab))] with n hun hvn
    by_cases hn : Even n
    · simpa only [q, if_pos hn] using (EReal.coe_lt_coe_iff.mp hun).le
    · simpa only [q, if_neg hn] using (EReal.coe_lt_coe_iff.mp hvn).le

theorem exercise_2_13_3_a :
    ∃ q : ℕ → ℚ, seqUpper (fun n => (q n : ℝ)) = ↑(√2) ∧
      seqLower (fun n => (q n : ℝ)) = ↑(-√2) := by
  exact prescribe_extremes _ _ (EReal.coe_le_coe_iff.mpr (neg_le_self (sqrt_nonneg _)))

abbrev RationalSequenceWithOppositeRootTwoLimits := exercise_2_13_3_a

theorem exercise_2_13_3_b :
    ∃ q : ℕ → ℚ, seqUpper (fun n => (q n : ℝ)) = ⊤ ∧
      seqLower (fun n => (q n : ℝ)) = ↑(√2) := by
  exact prescribe_extremes _ _ le_top

abbrev UnboundedRationalSequenceWithRootTwoLowerLimit := exercise_2_13_3_b

theorem exercise_2_13_3_c :
    ∃ q : ℕ → ℚ, seqUpper (fun n => (q n : ℝ)) = ↑π ∧
      seqLower (fun n => (q n : ℝ)) = ↑(exp 1) := by
  exact prescribe_extremes _ _ (EReal.coe_le_coe_iff.mpr (exp_one_lt_three.trans pi_gt_three).le)

abbrev RationalSequenceWithPiAndEulerLimits := exercise_2_13_3_c

end
end Bruckner.ElementaryRealAnalysis.Chapter02
