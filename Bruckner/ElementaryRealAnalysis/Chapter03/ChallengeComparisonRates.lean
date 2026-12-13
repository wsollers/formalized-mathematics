import Bruckner.ElementaryRealAnalysis.Chapter03.ChallengeComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt

/-! Exercise 3.12.5. Compare errors for finite limits and prefixes for divergent sums. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology
noncomputable section

/-- The comparison is applied to positive terms; the limit itself ignores finite changes. -/
abbrev exercise_3_12_5 (a b : ℕ → ℝ) : Prop :=
  Tendsto (fun k => a k / b k) atTop (𝓝 0)

abbrev VanishingTermRatio := exercise_3_12_5

namespace ChallengeComparison

abbrev prefixValue (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range n, a k

theorem increasing {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) : StrictMono (prefixValue a) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold prefixValue
  rw [sum_range_succ]
  exact lt_add_of_pos_right _ (ha n)

theorem partialPos {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {n : ℕ} (hn : 0 < n) :
    0 < prefixValue a n := by
  simpa only [prefixValue, sum_range_zero] using increasing ha hn

theorem tailPos {a : ℕ → ℝ} {x : ℝ} (ha : ∀ n, 0 < a n) (hs : OrderedSum a x)
    (n : ℕ) : 0 < x - prefixValue a n := by
  apply sub_pos.mpr
  refine (increasing ha n.lt_succ_self).trans_le (ge_of_tendsto hs ?_)
  exact (eventually_ge_atTop (n + 1)).mono fun _ h => (increasing ha).monotone h

theorem unbounded {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hd : ¬ ∃ x, OrderedSum a x) :
    Tendsto (prefixValue a) atTop atTop := by
  have hp := fun n => (ha n).le
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hp).mp
    (mt (ChallengeComparison.nonneg hp).mpr hd)

private theorem small {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hr : VanishingTermRatio a b)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, a n ≤ ε * b n := by
  exact eventually_atTop.1 (((tendsto_order.mp hr).2 ε hε).mono
    fun n h => ((div_lt_iff₀ (hb n)).mp h).le)

end ChallengeComparison

open ChallengeComparison

theorem exercise_3_12_5_a {a b : ℕ → ℝ} {x y : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hx : OrderedSum a x) (hy : OrderedSum b y) (hr : VanishingTermRatio a b) :
    VanishingTermRatio (fun n => x - prefixValue a n) (fun n => y - prefixValue b n) := by
  refine tendsto_order.mpr ⟨fun c hc => .of_forall fun n =>
    hc.trans (div_pos (tailPos ha hx n) (tailPos hb hy n)), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := small hb hr (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := theorem_3_10 ((p145_l26 a n x).mp hx)
    (theorem_3_9 ((p145_l26 b n y).mp hy) (ε / 2))
    (fun k => hN (n + k) (hn.trans (Nat.le_add_right n k)))
  exact ((div_le_iff₀ (tailPos hb hy n)).mpr h).trans_lt (half_lt_self hε)

abbrev VanishingRelativeRemainders := @exercise_3_12_5_a

theorem exercise_3_12_5_b {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hx : ¬ ∃ x, OrderedSum a x) (hy : ¬ ∃ y, OrderedSum b y) (hr : VanishingTermRatio a b) :
    Tendsto (prefixValue a) atTop atTop ∧ Tendsto (prefixValue b) atTop atTop ∧
      VanishingTermRatio (prefixValue a) (prefixValue b) := by
  have ht := unbounded hb hy
  refine ⟨unbounded ha hx, ht, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro c hc
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hc.trans (div_pos (partialPos ha hn) (partialPos hb hn))
  · intro ε hε
    obtain ⟨N, hN⟩ := small hb hr (half_pos hε)
    have he := (tendsto_order.mp (ht.const_div_atTop (prefixValue a N))).2 _ (half_pos hε)
    filter_upwards [he, eventually_ge_atTop N, eventually_gt_atTop 0] with n h hn hn'
    have hp := partialPos hb hn'
    have h₁ := (div_lt_iff₀ hp).mp h
    have h₂ : prefixValue a n - prefixValue a N ≤ ε / 2 * (prefixValue b n - prefixValue b N) := by
      unfold prefixValue
      rw [← sum_Ico_eq_sub _ hn, ← sum_Ico_eq_sub _ hn, mul_sum]
      exact sum_le_sum fun k hk => hN k (mem_Ico.mp hk).1
    have h₃ : 0 ≤ prefixValue b N := sum_nonneg fun k _ => (hb k).le
    apply (div_lt_iff₀ hp).mpr
    nlinarith [mul_nonneg hε.le h₃]

abbrev VanishingRelativeDivergentPrefixes := @exercise_3_12_5_b

theorem exercise_3_12_5_c :
    ∃ (a b : ℕ → ℝ) (x y : ℝ), (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧
      OrderedSum a x ∧ OrderedSum b y ∧ VanishingTermRatio a b ∧ y < x ∧
      ¬ VanishingTermRatio b a := by
  let a (n : ℕ) := 2 * (1 / 4 : ℝ) ^ n
  let b (n : ℕ) := (1 / 2 : ℝ) ^ n
  have ha (n) : 0 < a n := by unfold a; positivity
  have hb (n) : 0 < b n := by unfold b; positivity
  have hr : VanishingTermRatio a b := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (1 / 4) / (1 / 2)) (by norm_num)).const_mul 2
    rw [mul_zero] at h
    exact h.congr fun n => by rw [div_pow, ← mul_div_assoc]
  refine ⟨a, b, 2 * (1 - 1 / 4)⁻¹, (1 - 1 / 2)⁻¹, ha, hb, ?_, ?_, hr, by norm_num, ?_⟩
  · exact theorem_3_9 (hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).tendsto_sum_nat 2
  · exact (hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).tendsto_sum_nat
  · intro h
    obtain ⟨n, hn, hn'⟩ := (((tendsto_order.mp hr).2 1 one_pos).and
      ((tendsto_order.mp h).2 1 one_pos)).exists
    exact ((div_lt_one (hb n)).mp hn).not_ge ((div_lt_one (ha n)).mp hn').le

abbrev RelativeDecayAndTotalOrderAreIndependent := exercise_3_12_5_c

theorem exercise_3_12_5_d (p q : ℝ) :
    VanishingTermRatio (fun n => 1 / ((n : ℝ) + 1) ^ p)
      (fun n => 1 / ((n : ℝ) + 1) ^ q) ↔ q < p := by
  have he (n : ℕ) : 1 / ((n : ℝ) + 1) ^ p / (1 / ((n : ℝ) + 1) ^ q) =
      ((n : ℝ) + 1) ^ (q - p) := by
    rw [Real.rpow_sub (by positivity : 0 < (n : ℝ) + 1), div_div_div_cancel_left' _ _ one_ne_zero]
  unfold VanishingTermRatio exercise_3_12_5
  simp only [he]
  constructor
  · intro h
    by_contra hq
    have hle := le_of_not_gt hq
    obtain ⟨n, hn⟩ := ((tendsto_order.mp h).2 1 one_pos).exists
    exact hn.not_ge (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n))
      (sub_nonneg.mpr hle))
  · intro h
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    rw [← neg_sub]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp ht

abbrev RelativeDecayOfPowerSeriesTerms := exercise_3_12_5_d

theorem exercise_3_12_5_e {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    VanishingTermRatio (fun n => r ^ (n + 1)) (fun n => s ^ (n + 1)) ↔ r < s := by
  unfold VanishingTermRatio exercise_3_12_5
  simp only [← div_pow]
  rw [tendsto_add_atTop_iff_nat (f := fun n => (r / s) ^ n) 1,
    tendsto_pow_atTop_nhds_zero_iff, abs_of_pos (div_pos hr hs), div_lt_one hs]

abbrev RelativeDecayOfGeometricTerms := @exercise_3_12_5_e

theorem note_62 {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hd : ¬ ∃ y, OrderedSum b y) :
    let u := fun k => (prefixValue b (k + 1) - prefixValue b k) / prefixValue b (k + 1)
    (∀ k, 0 < u k) ∧ VanishingTermRatio u b ∧ (¬ ∃ x, OrderedSum u x) ∧
      ¬ ∃ x, OrderedSum (fun k => u (k + 1)) x := by
  intro u
  have hu (k : ℕ) : u k = b k / prefixValue b (k + 1) := by
    simp only [u, prefixValue, sum_range_succ, add_sub_cancel_left]
  have hp (k : ℕ) : 0 < u k := by
    rw [hu]
    exact div_pos (hb k) (partialPos hb (Nat.succ_pos k))
  have ht := unbounded hb hd
  have hr : VanishingTermRatio u b := by
    refine ((ht.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop).congr fun k => ?_
    change (prefixValue b (k + 1))⁻¹ = u k / b k
    rw [hu]
    have hk := hb k
    have hp' := partialPos hb (Nat.succ_pos k)
    field_simp <;> ring
  have hd' : ¬ ∃ x, OrderedSum u x := by
    rintro ⟨x, hx⟩
    have hx' : Tendsto (prefixValue u) atTop (𝓝 x) := hx
    have lower (n : ℕ) : 1 ≤ x - prefixValue u n := by
      have h₁ := (ht.const_div_atTop (prefixValue b n)).const_sub 1
      rw [sub_zero] at h₁
      refine le_of_tendsto_of_tendsto h₁ (hx'.sub_const (prefixValue u n)) ?_
      filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 0] with m hm hm'
      have hpos := partialPos hb hm'
      have hle : prefixValue b m - prefixValue b n ≤
          (prefixValue u m - prefixValue u n) * prefixValue b m := by
        rw [show prefixValue b m - prefixValue b n = ∑ k ∈ Ico n m, b k from
          (sum_Ico_eq_sub _ hm).symm, show prefixValue u m - prefixValue u n = ∑ k ∈ Ico n m, u k from
          (sum_Ico_eq_sub _ hm).symm, sum_mul]
        refine sum_le_sum fun k hk => ?_
        calc
          b k = u k * prefixValue b (k + 1) := by
            rw [hu, div_mul_cancel₀ _ (partialPos hb (Nat.succ_pos k)).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((increasing hb).monotone (mem_Ico.mp hk).2) (hp k).le
      change 1 - prefixValue b n / prefixValue b m ≤ prefixValue u m - prefixValue u n
      rw [← div_self hpos.ne', ← sub_div]
      exact (div_le_iff₀ hpos).mpr hle
    have h := ge_of_tendsto (hx'.const_sub x) (.of_forall lower)
    linarith
  refine ⟨hp, hr, hd', ?_⟩
  simpa only [Nat.add_comm 1] using mt (theorem_3_11 u 1).mpr hd'

abbrev NormalizedIncrementsStillDiverge := @note_62

theorem exercise_3_12_5_h {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hd : ¬ ∃ y, OrderedSum b y) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ VanishingTermRatio a b ∧ ¬ ∃ x, OrderedSum a x := by
  obtain ⟨hp, hr, hu, _⟩ := note_62 hb hd
  exact ⟨_, hp, hr, hu⟩

abbrev SlowerDivergentSeries := @exercise_3_12_5_h

theorem exercise_3_12_5_i {a : ℕ → ℝ} {x : ℝ} (ha : ∀ n, 0 < a n) (hx : OrderedSum a x) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ VanishingTermRatio a b ∧ ∃ y, OrderedSum b y := by
  let t (n) := x - prefixValue a n
  let s (n) := Real.sqrt (t n)
  let b (n) := s n - s (n + 1)
  have ht (n) : 0 < t n := tailPos ha hx n
  have hb (n) : 0 < b n := sub_pos.mpr
    (Real.sqrt_lt_sqrt (ht (n + 1)).le (sub_lt_sub_left (increasing ha n.lt_succ_self) x))
  have hx' : Tendsto (prefixValue a) atTop (𝓝 x) := hx
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [sub_self, Real.sqrt_zero] using (hx'.const_sub x).sqrt
  refine ⟨b, hb, ?_, s 0, ?_⟩
  · have h := hs.add (hs.comp (tendsto_add_atTop_nat 1))
    rw [zero_add] at h
    refine h.congr fun n => ?_
    change s n + s (n + 1) = a n / b n
    rw [eq_div_iff (hb n).ne']
    change (s n + s (n + 1)) * (s n - s (n + 1)) = a n
    rw [← sq_sub_sq, show s n ^ 2 = t n from Real.sq_sqrt (ht n).le,
      show s (n + 1) ^ 2 = t (n + 1) from Real.sq_sqrt (ht (n + 1)).le]
    simp only [t, prefixValue, sum_range_succ]
    ring
  · unfold OrderedSum definition_3_6
    simpa only [b, sum_range_sub', sub_zero] using hs.const_sub (s 0)

abbrev SlowerConvergentSeriesFromSquareRootTails := @exercise_3_12_5_i

theorem exercise_3_12_5_j :
    ¬ ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ (¬ ∃ y, OrderedSum b y) ∧
      ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → (¬ ∃ x, OrderedSum a x) →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * b n ≤ a n := by
  rintro ⟨b, hb, hd, hall⟩
  obtain ⟨a, ha, hr, hda⟩ := exercise_3_12_5_h hb hd
  obtain ⟨c, hc, h⟩ := hall a ha hda
  obtain ⟨n, hn, hn'⟩ := (h.and ((tendsto_order.mp hr).2 c hc)).exists
  exact (not_lt_of_ge hn) ((div_lt_iff₀ (hb n)).mp hn')

abbrev NoUniversalDivergentMinorant := exercise_3_12_5_j

end
end Bruckner.ElementaryRealAnalysis.Chapter03
