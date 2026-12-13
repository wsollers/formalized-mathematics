import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §§3.6.9–10. Extrema are extended-real; the terms and the prefix limits are real. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

noncomputable section

namespace Advanced

abbrev lower (f : ℕ → ℝ) := liminf (fun k => (f k : EReal)) atTop
abbrev upper (f : ℕ → ℝ) := limsup (fun k => (f k : EReal)) atTop
abbrev ratio (a : ℕ → ℝ) (n : ℕ) := a (n + 1) / a n
abbrev kummer (a d : ℕ → ℝ) (n : ℕ) := d n * a n / a (n + 1) - d (n + 1)
abbrev index (n : ℕ) : ℝ := (n : ℝ) + 1
abbrev raabe (a : ℕ → ℝ) (n : ℕ) := index n * (a n / a (n + 1) - 1)

lemma index_pos (n : ℕ) : 0 < index n := by unfold index; positivity

lemma index_succ (n : ℕ) : index (n + 1) = index n + 1 := by simp [index]

lemma index_top : Tendsto index atTop atTop := by
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma nonneg_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (∃ x, OrderedSum a x) ↔ Summable a := by
  exact Criteria.nonneg ha

lemma below {f : ℕ → ℝ} {x : ℝ} (h : (x : EReal) < lower f) :
    ∀ᶠ n in atTop, x < f n := by
  simpa only [EReal.coe_lt_coe_iff] using eventually_lt_of_lt_liminf h

lemma above {f : ℕ → ℝ} {x : ℝ} (h : upper f < (x : EReal)) :
    ∀ᶠ n in atTop, f n < x := by
  simpa only [EReal.coe_lt_coe_iff] using eventually_lt_of_limsup_lt h

lemma lower_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) : lower f = x := by
  exact (EReal.tendsto_coe.mpr h).liminf_eq

lemma upper_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) : upper f = x := by
  exact (EReal.tendsto_coe.mpr h).limsup_eq

lemma harmonic : ¬ ∃ x, OrderedSum (fun n => 1 / index n) x := by
  rw [nonneg_iff (fun n => (one_div_pos.mpr (index_pos n)).le)]
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa [index] using h

lemma compare_sum {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : Summable b) (h : ∀ᶠ n in atTop, a n ≤ b n) : Summable a := by
  apply Summable.of_norm_bounded_eventually_nat hb
  filter_upwards [h] with n hn
  rwa [Real.norm_eq_abs, abs_of_nonneg (ha n)]

lemma kummer_converges {a d : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 ≤ d n)
    (h : 0 < lower (kummer a d)) : ∃ x, OrderedSum a x := by
  obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
  have hc0 : 0 < c := by exact_mod_cast hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (below hc')
  apply (theorem_3_11 a (N + 1)).mpr
  rw [nonneg_iff (fun n => (ha (N + 1 + n)).le)]
  apply summable_of_sum_range_le (c := d N * a N / c) (fun n => (ha (N + 1 + n)).le)
  intro m
  have step (k : ℕ) : c * a (N + 1 + k) ≤
      d (N + k) * a (N + k) - d (N + (k + 1)) * a (N + (k + 1)) := by
    have hh := hN (N + k) (Nat.le_add_right _ _)
    unfold kummer at hh
    have h' := (lt_div_iff₀ (ha _)).mp (lt_sub_iff_add_lt.mp hh)
    rw [show N + 1 + k = N + k + 1 by omega, ← Nat.add_assoc]
    linarith
  rw [le_div_iff₀ hc0, mul_comm, mul_sum]
  refine (sum_le_sum (fun k _ => step k)).trans ?_
  rw [sum_range_sub' (fun k => d (N + k) * a (N + k)), Nat.add_zero]
  exact sub_le_self _ (mul_nonneg (hd _) (ha _).le)

lemma kummer_diverges {a d : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 ≤ d n)
    (hd' : ∀ᶠ n in atTop, 0 < d n) (h : ∀ᶠ n in atTop, kummer a d n ≤ 0)
    (hn : ¬ ∃ x, OrderedSum (fun n => 1 / d n) x) : ¬ ∃ x, OrderedSum a x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd'.and h)
  have hC := mul_pos (hN N le_rfl).1 (ha N)
  have bound (k : ℕ) (hk : N ≤ k) : d N * a N ≤ d k * a k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact ih.trans ((div_le_iff₀ (ha _)).mp (sub_nonpos.mp (hN k hk).2))
  rw [nonneg_iff (fun n => (ha n).le)]
  intro hs
  apply hn
  rw [nonneg_iff (fun n => one_div_nonneg.mpr (hd n))]
  apply compare_sum (fun n => one_div_nonneg.mpr (hd n)) (hs.div_const (d N * a N))
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [div_le_div_iff₀ (hN k hk).1 hC, one_mul, mul_comm (a k)]
  exact bound k hk

end Advanced

open Advanced

theorem theorem_3_37 {a d : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n) :
    (0 < lower (kummer a d) → ∃ x, OrderedSum a x) ∧
    ((∀ᶠ n in atTop, kummer a d n ≤ 0) →
      (¬ ∃ x, OrderedSum (fun n => 1 / d n) x) → ¬ ∃ x, OrderedSum a x) := by
  exact ⟨kummer_converges ha (fun n => (hd n).le),
    kummer_diverges ha (fun n => (hd n).le) (.of_forall hd)⟩

abbrev KummerTests := @theorem_3_37

theorem p178_l06_counterexample :
    let a := fun n : ℕ => (1 / 2 : ℝ) ^ n
    let d := fun _ : ℕ => (1 : ℝ)
    (∀ n, 0 < a n ∧ 0 < d n ∧ 1 / 2 < kummer a d n) ∧
      (¬ 1 / 2 * a 1 < d 1 * a 1 - d 1 * a 1) ∧
      (¬ 1 / 2 * (a 1 + a 2) < d 1 * a 1 - d 2 * a 2) ∧
      1 / 2 * (a 1 + a 2) < d 0 * a 0 - d 2 * a 2 := by
  intro a d
  refine ⟨fun n => ?_, by norm_num [a, d]⟩
  have hp : 0 < a n := by unfold a; positivity
  refine ⟨hp, zero_lt_one, ?_⟩
  have hs : a (n + 1) = a n * (1 / 2) := pow_succ _ _
  rw [kummer, hs, lt_sub_iff_add_lt, lt_div_iff₀ (mul_pos hp (by norm_num))]
  unfold d
  linarith

abbrev KummerFirstStepIndexObstruction := p178_l06_counterexample

theorem p178_l06_corrected {a d : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n) (h : ∀ k ≥ N, c < kummer a d k) (p : ℕ) :
    c * (∑ i ∈ range (p + 1), a (N + i + 1)) <
      d N * a N - d (N + p + 1) * a (N + p + 1) ∧
    d N * a N - d (N + p + 1) * a (N + p + 1) < d N * a N := by
  refine ⟨?_, sub_lt_self _ (mul_pos (hd _) (ha _))⟩
  rw [mul_sum, Nat.add_assoc N p 1]
  have he := sum_range_sub' (fun i => d (N + i) * a (N + i)) (p + 1)
  simp only [Nat.add_zero] at he
  rw [← he]
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
  intro i _
  have hh := (lt_div_iff₀ (ha _)).mp (lt_sub_iff_add_lt.mp (h (N + i) (by omega)))
  rw [← Nat.add_assoc]
  linarith

abbrev KummerTelescopingBound := @p178_l06_corrected

theorem p178_l26 {a d : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n)
    (h : upper (kummer a d) < 0) (hn : ¬ ∃ x, OrderedSum (fun n => 1 / d n) x) :
    (∀ᶠ n in atTop, kummer a d n ≤ 0) ∧ ¬ ∃ x, OrderedSum a x := by
  have he := (above (x := 0) (by simpa using h : upper (kummer a d) < ((0 : ℝ) : EReal))).mono
    (fun _ hn => hn.le)
  exact ⟨he, (theorem_3_37 ha hd).2 he hn⟩

abbrev KummerUpperLimitDivergence := @p178_l26

theorem exercise_3_6_10 {a b c : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n) :
    (upper (fun n => a n / b n) < ⊤ → (∃ x, OrderedSum b x) → ∃ x, OrderedSum a x) ∧
    (0 < lower (fun n => a n / c n) → (¬ ∃ x, OrderedSum c x) → ¬ ∃ x, OrderedSum a x) := by
  rw [nonneg_iff (fun n => (ha n).le), nonneg_iff (fun n => (hb n).le),
    nonneg_iff (fun n => (hc n).le)]
  constructor
  · intro h hs
    obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real h
    apply compare_sum (fun n => (ha n).le) (hs.mul_left r)
    filter_upwards [above hr] with n hn using ((div_lt_iff₀ (hb n)).mp hn).le
  · intro h hn hs
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
    have hr0 : 0 < r := by exact_mod_cast hr
    apply hn
    apply compare_sum (fun n => (hc n).le) (hs.div_const r)
    filter_upwards [below hr'] with n hn
    rw [le_div_iff₀ hr0, mul_comm]
    exact ((lt_div_iff₀ (hc n)).mp hn).le

abbrev ComparisonByUpperAndLowerLimits := @exercise_3_6_10

theorem exercise_3_6_11_a {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (h : upper (ratio a) < 1) :
    ∃ x, OrderedSum a x := by
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
  have hr1 : r < 1 := by exact_mod_cast hr'
  rw [nonneg_iff (fun n => (ha n).le)]
  apply summable_of_ratio_norm_eventually_le hr1
  filter_upwards [above hr] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ha _), abs_of_pos (ha _)]
  exact ((div_lt_iff₀ (ha n)).mp hn).le

abbrev RatioUpperLimitConvergence := @exercise_3_6_11_a

theorem exercise_3_6_11_b {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (h : 1 < lower (ratio a)) :
    (¬ ∃ x, OrderedSum a x) ∧ Tendsto a atTop atTop := by
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real h
  have hr1 : 1 < r := by exact_mod_cast hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (below hr')
  have ht : Tendsto a atTop atTop := by
    apply (tendsto_add_atTop_iff_nat N).mp
    apply tendsto_atTop_of_geom_le (v := fun k => a (k + N)) (ha (0 + N)) hr1
    intro k
    rw [show k + 1 + N = k + N + 1 by omega]
    exact ((lt_div_iff₀ (ha _)).mp (hN (k + N) (by omega))).le
  exact ⟨fun ⟨_, hx⟩ => not_tendsto_atTop_of_tendsto_nhds (p149_l27 hx) ht, ht⟩

abbrev RatioLowerLimitGrowth := @exercise_3_6_11_b

theorem example_3_38 {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 < a n)
    (h : Tendsto (ratio a) atTop (𝓝 r)) :
    (r ≠ 0 → Tendsto (kummer a (fun _ => 1)) atTop (𝓝 (1 / r - 1))) ∧
    (r < 1 → ∃ x, OrderedSum a x) ∧ (1 < r → ¬ ∃ x, OrderedSum a x) := by
  refine ⟨fun hr => ?_, fun hr => exercise_3_6_11_a ha ?_,
    fun hr => (exercise_3_6_11_b ha ?_).1⟩
  · rw [one_div]
    apply ((h.inv₀ hr).sub_const 1).congr'
    filter_upwards with n
    rw [kummer, ratio, one_mul, inv_div]
  · rw [upper_eq h]; exact_mod_cast hr
  · rw [lower_eq h]; exact_mod_cast hr

abbrev UnitWeightsGiveRatioTest := @example_3_38

theorem theorem_3_39 {a : ℕ → ℝ} {l : ℝ} (ha : ∀ n, 0 < a n)
    (h : Tendsto (raabe a) atTop (𝓝 l)) :
    (1 < l → ∃ x, OrderedSum a x) ∧ (l < 1 → ¬ ∃ x, OrderedSum a x) := by
  have ht : Tendsto (kummer a index) atTop (𝓝 (l - 1)) := by
    apply (h.sub_const 1).congr'
    exact .of_forall fun n => by simp only [kummer, raabe, index_succ]; ring
  constructor
  · intro hl
    apply (theorem_3_37 ha index_pos).1
    rw [lower_eq ht]
    exact_mod_cast sub_pos.mpr hl
  · intro hl
    refine (theorem_3_37 ha index_pos).2 ?_ harmonic
    exact ht.eventually_le_const (sub_neg.mpr hl)

abbrev RaabeStrictCases := @theorem_3_39

end

end Bruckner.ElementaryRealAnalysis.Chapter03
