import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTests
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exercises 3.6.11–14. The exponent at position `n` uses the book index `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Advanced
open scoped Topology

namespace Advanced

noncomputable abbrev root (a : ℕ → ℝ) (n : ℕ) : ℝ := a n ^ (index n)⁻¹

lemma root_pow {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (n : ℕ) :
    root a n ^ (n + 1) = a n := by
  simpa [root, index] using Real.rpow_inv_natCast_pow (ha n).le (Nat.succ_ne_zero n)

lemma geometric_root {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (root (fun n => c * r ^ (n + 1))) atTop (𝓝 r) := by
  have ht : Tendsto (fun n => c ^ (index n)⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Pi.inv_apply] using
      (tendsto_const_nhds (x := c)).rpow index_top.inv_tendsto_atTop (.inl hc.ne')
  have he (n : ℕ) : (r ^ (n + 1)) ^ (index n)⁻¹ = r := by
    simpa [index] using Real.pow_rpow_inv_natCast hr.le (Nat.succ_ne_zero n)
  have h := ht.mul_const r
  rw [one_mul] at h
  apply h.congr'
  filter_upwards with n
  rw [root, Real.mul_rpow hc.le (pow_nonneg hr.le _), he]

lemma root_lower_bound {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ n in atTop, r < ratio a n) : (r : EReal) ≤ lower (root a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let c := a N / r ^ (N + 1)
  have hc : 0 < c := div_pos (ha _) (pow_pos hr _)
  have hb (n : ℕ) (hn : N ≤ n) : c * r ^ (n + 1) ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (pow_pos hr _).ne').le
    | succ k hk ih =>
      have hs := ((lt_div_iff₀ (ha k)).mp (hN k hk)).le
      calc
        _ = r * (c * r ^ (k + 1)) := by rw [pow_succ r (k + 1)]; ring
        _ ≤ r * a k := mul_le_mul_of_nonneg_left ih hr.le
        _ ≤ _ := hs
  rw [← lower_eq (geometric_root hc hr)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow (by positivity) (hb n hn)
    (inv_nonneg.mpr (index_pos _).le))

lemma root_upper_bound {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ n in atTop, ratio a n < r) : upper (root a) ≤ (r : EReal) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let c := a N / r ^ (N + 1)
  have hc : 0 < c := div_pos (ha _) (pow_pos hr _)
  have hb (n : ℕ) (hn : N ≤ n) : a n ≤ c * r ^ (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (pow_pos hr _).ne').symm.le
    | succ k hk ih =>
      have hs := ((div_lt_iff₀ (ha k)).mp (hN k hk)).le
      calc
        _ ≤ r * a k := hs
        _ ≤ r * (c * r ^ (k + 1)) := mul_le_mul_of_nonneg_left ih hr.le
        _ = _ := by rw [pow_succ r (k + 1)]; ring
  rw [← upper_eq (geometric_root hc hr)]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow (ha n).le (hb n hn)
    (inv_nonneg.mpr (index_pos _).le))

lemma nonnegative_lower {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) : 0 ≤ lower a := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  exact .of_forall fun n => EReal.coe_le_coe_iff.mpr (ha n).le

lemma nonnegative_upper {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) : 0 ≤ upper a :=
  (nonnegative_lower ha).trans liminf_le_limsup

end Advanced

theorem exercise_3_6_12_a {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (h : upper (root a) < 1) :
    ∃ x, OrderedSum a x := by
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
  have hp : 0 ≤ upper (root a) :=
    nonnegative_upper (fun n => Real.rpow_pos_of_pos (ha n) _)
  have hr0 : 0 < r := by exact_mod_cast hp.trans_lt hr
  have hr1 : r < 1 := by exact_mod_cast hr'
  have hs := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0.le hr1)
  rw [nonneg_iff (fun n => (ha n).le)]
  apply compare_sum (fun n => (ha n).le) hs
  filter_upwards [above hr] with n hn
  rw [← root_pow ha n]
  exact pow_le_pow_left₀ (Real.rpow_pos_of_pos (ha n) _).le hn.le _

abbrev RootUpperLimitConvergence := @exercise_3_6_12_a

theorem exercise_3_6_12_b {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (h : 1 < upper (root a)) :
    (¬ ∃ x, OrderedSum a x) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop atTop := by
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
  have hr1 : 1 < r := by exact_mod_cast hr
  have hf : ∃ᶠ n in atTop, r < root a n := by
    simpa only [EReal.coe_lt_coe_iff] using frequently_lt_of_lt_limsup (h := hr')
  obtain ⟨φ, hφ, hfφ⟩ := extraction_of_frequently_atTop hf
  have ht : Tendsto (a ∘ φ) atTop atTop := by
    have hφ' : Tendsto (fun n => φ n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ _) hφ.tendsto_atTop
    refine tendsto_atTop_mono ?_ ((tendsto_pow_atTop_atTop_of_one_lt hr1).comp hφ')
    intro n
    simp only [Function.comp_apply]
    rw [← root_pow ha (φ n)]
    exact pow_le_pow_left₀ (zero_le_one.trans hr1.le) (hfφ n).le _
  exact ⟨fun ⟨_, hx⟩ => not_tendsto_atTop_of_tendsto_nhds
    ((p149_l27 hx).comp hφ.tendsto_atTop) ht, φ, hφ, ht⟩

abbrev RootUpperLimitEscapingSubsequence := @exercise_3_6_12_b

theorem exercise_3_6_13 {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    lower (ratio a) ≤ lower (root a) ∧ lower (root a) ≤ upper (root a) ∧
    upper (root a) ≤ upper (ratio a) := by
  refine ⟨?_, liminf_le_limsup, ?_⟩
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    have hp : 0 ≤ lower (root a) :=
      nonnegative_lower (fun n => Real.rpow_pos_of_pos (ha n) _)
    have hr0 : 0 < r := by exact_mod_cast hp.trans_lt hr
    exact hr.not_ge (root_lower_bound ha hr0 (below hr'))
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    have hp : 0 ≤ upper (ratio a) := nonnegative_upper (fun n => div_pos (ha (n + 1)) (ha n))
    have hr0 : 0 < r := by exact_mod_cast hp.trans_lt hr
    exact hr'.not_ge (root_upper_bound ha hr0 (above hr))

abbrev RootExtremaLieBetweenRatioExtrema := @exercise_3_6_13

theorem p191_l28 {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    (upper (ratio a) < 1 → upper (root a) < 1) ∧
    (1 < lower (ratio a) → 1 < upper (root a)) := by
  obtain ⟨hl, hm, hu⟩ := exercise_3_6_13 ha
  exact ⟨fun h => hu.trans_lt h, fun h => h.trans_le (hl.trans hm)⟩

abbrev RootTestInheritsDecisiveRatios := @p191_l28

theorem p176_l51 :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto (ratio a) atTop (𝓝 1) ∧ ∃ x, OrderedSum a x) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto (ratio b) atTop (𝓝 1) ∧ ¬ ∃ x, OrderedSum b x) := by
  let b (n : ℕ) := 1 / index n
  have hb (n : ℕ) : 0 < b n := one_div_pos.mpr (index_pos n)
  have ht : Tendsto (ratio b) atTop (𝓝 1) := by
    have h := (index_top.const_div_atTop 1).const_add 1
    rw [add_zero] at h
    have h' := h.inv₀ one_ne_zero
    rw [inv_one] at h'
    apply h'.congr'
    filter_upwards with n
    have hn := index_pos n
    simp only [ratio, b, index_succ]
    field_simp
  have hs : Summable (fun n => b n ^ 2) := by
    simpa [b, index, div_pow] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine ⟨⟨fun n => b n ^ 2, fun n => pow_pos (hb n) _, ?_, _, hs.hasSum.tendsto_sum_nat⟩,
    ⟨b, hb, ht, harmonic⟩⟩
  have hs' := ht.pow 2
  rw [one_pow] at hs'
  apply hs'.congr'
  filter_upwards with n
  simp only [ratio, div_pow]

abbrev RatioOneOppositeOutcomes := p176_l51

theorem exercise_3_6_11_c :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ lower (ratio a) ≤ 1 ∧ 1 ≤ upper (ratio a) ∧
      ∃ x, OrderedSum a x) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ lower (ratio b) ≤ 1 ∧ 1 ≤ upper (ratio b) ∧
      ¬ ∃ x, OrderedSum b x) := by
  obtain ⟨⟨a, ha, h, hs⟩, ⟨b, hb, h', hd⟩⟩ := p176_l51
  exact ⟨⟨a, ha, (lower_eq h).le, (upper_eq h).ge, hs⟩,
    ⟨b, hb, (lower_eq h').le, (upper_eq h').ge, hd⟩⟩

abbrev InconclusiveRatioInterval := exercise_3_6_11_c

theorem exercise_3_6_12_c :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ upper (root a) = 1 ∧ ∃ x, OrderedSum a x) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ upper (root b) = 1 ∧ ¬ ∃ x, OrderedSum b x) := by
  have he (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (h : Tendsto (ratio a) atTop (𝓝 1)) :
      upper (root a) = 1 := by
    obtain ⟨hl, hm, hu⟩ := exercise_3_6_13 ha
    exact le_antisymm (hu.trans (upper_eq h).le) ((lower_eq h).ge.trans (hl.trans hm))
  obtain ⟨⟨a, ha, h, hs⟩, ⟨b, hb, h', hd⟩⟩ := p176_l51
  exact ⟨⟨a, ha, he a ha h, hs⟩, ⟨b, hb, he b hb h', hd⟩⟩

abbrev InconclusiveRootBoundary := exercise_3_6_12_c

theorem exercise_3_6_14 :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ lower (ratio a) < 1 ∧ 1 < upper (ratio a) ∧
      upper (root a) < 1 ∧ ∃ s, OrderedSum a s) ∧
    (let b := fun n : ℕ => 1 / (n.factorial : ℝ)
     (∀ n, ratio b n = 1 / index n) ∧ Tendsto (ratio b) atTop (𝓝 0) ∧ ∃ s, OrderedSum b s) := by
  let a (n : ℕ) : ℝ := (if Even n then 1 else 4) * (1 / 2) ^ (n + 1)
  have ha (n : ℕ) : 0 < a n := by unfold a; split <;> positivity
  have hu : upper (root a) < 1 := by
    have ht := geometric_root (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2)
    refine lt_of_le_of_lt ?_ (show ((1 / 2 : ℝ) : EReal) < 1 by exact_mod_cast
      (show (1 / 2 : ℝ) < 1 by norm_num))
    rw [← upper_eq ht]
    refine limsup_le_limsup ?_
    filter_upwards with n
    have hb : a n ≤ 4 * (1 / 2 : ℝ) ^ (n + 1) := by
      unfold a
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      split <;> norm_num
    exact EReal.coe_le_coe_iff.mpr
      (Real.rpow_le_rpow (ha n).le hb (inv_nonneg.mpr (index_pos _).le))
  refine ⟨⟨a, ha, ?_, ?_, hu, exercise_3_6_12_a ha hu⟩, ?_⟩
  · have h : ∃ᶠ n in atTop, (ratio a n : EReal) ≤ ((1 / 8 : ℝ) : EReal) := by
      apply Nat.frequently_odd.mono
      intro n hn
      have he := Nat.not_even_iff_odd.mpr hn
      apply EReal.coe_le_coe_iff.mpr
      rw [ratio, div_le_iff₀ (ha n)]
      simp only [a, Nat.even_add_one, he, not_false_eq_true, if_true, if_false, pow_succ]
      exact le_of_eq (by ring)
    exact lt_of_le_of_lt (liminf_le_of_frequently_le' h)
      (by exact_mod_cast (show (1 / 8 : ℝ) < 1 by norm_num))
  · have h : ∃ᶠ n in atTop, ((2 : ℝ) : EReal) ≤ (ratio a n : EReal) := by
      apply Nat.frequently_even.mono
      intro n hn
      apply EReal.coe_le_coe_iff.mpr
      rw [ratio, le_div_iff₀ (ha n)]
      simp only [a, Nat.even_add_one, hn, not_true_eq_false, if_true, if_false, pow_succ]
      exact le_of_eq (by ring)
    exact lt_of_lt_of_le (by exact_mod_cast (show (1 : ℝ) < 2 by norm_num))
      (le_limsup_of_frequently_le' h)
  · intro b
    have hb (n : ℕ) : 0 < b n := by
      have := Nat.factorial_pos n
      unfold b
      positivity
    have he (n : ℕ) : ratio b n = 1 / index n := by
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      simp only [ratio, b, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, index]
      field_simp
    have ht : Tendsto (ratio b) atTop (𝓝 0) := by
      simpa only [funext he] using (index_top.const_div_atTop 1)
    exact ⟨he, ht, (example_3_38 hb ht).2.1 zero_lt_one⟩

abbrev OscillatingRatioAndFactorialExamples := exercise_3_6_14

theorem p179_l31_zero :
    let a := fun n : ℕ => 1 / (n.factorial : ℝ)
    (∀ n, 0 < a n) ∧ Tendsto (ratio a) atTop (𝓝 0) ∧
      Tendsto (kummer a (fun _ => 1)) atTop atTop ∧ ∃ s, OrderedSum a s := by
  intro a
  obtain ⟨he, ht, hs⟩ := exercise_3_6_14.2
  refine ⟨fun n => ?_, ht, ?_, hs⟩
  · have := Nat.factorial_pos n
    unfold a
    positivity
  · apply (tendsto_natCast_atTop_atTop (R := ℝ)).congr'
    filter_upwards with n
    have h : a n / a (n + 1) = index n := by
      have h' : a (n + 1) / a n = 1 / index n := he n
      rw [← inv_div, h', one_div, inv_inv]
    rw [kummer, one_mul, h, index, add_sub_cancel_right]

abbrev ZeroRatioNeedsInfiniteReciprocalLimit := p179_l31_zero

end Bruckner.ElementaryRealAnalysis.Chapter03
