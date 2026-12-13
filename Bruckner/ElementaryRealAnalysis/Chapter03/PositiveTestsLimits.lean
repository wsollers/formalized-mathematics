import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTestsRoot
import Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTestsIntegral
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Exercises 3.6.5–3.6.9. Extended limits include unbounded subsequences. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter PositiveTest
open scoped Topology
noncomputable section

namespace PositiveTest

def weighted (a : ℕ → ℝ) (n : ℕ) : EReal := ↑(Real.sqrt (index n) * a n)

def dyad (m : ℕ) := 2^m - 1

def spikes : ℕ → ℝ := (Set.range dyad).indicator (fun n => 1 / Real.sqrt (index n))

lemma dyad_mono : StrictMono dyad := by
  intro m n h
  have hlt : (2 : ℕ)^m < 2^n := pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) h
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  unfold dyad
  omega

lemma spike_at (m : ℕ) : spikes (dyad m) = 1 / Real.sqrt ((2 : ℝ)^m) := by
  rw [spikes, Set.indicator_of_mem (Set.mem_range_self m)]
  simp only [dyad, cast_block]

lemma spike_nonneg (n : ℕ) : 0 ≤ spikes n := by
  by_cases h : n ∈ Set.range dyad
  · rw [spikes, Set.indicator_of_mem h]
    positivity
  · simp [spikes, Set.indicator_of_notMem h]

lemma half_weight (n : ℕ) : weighted (fun k => 1 / Real.sqrt (index k)) n = 1 := by
  simp only [weighted]
  rw [one_div, mul_inv_cancel₀ (Real.sqrt_pos.mpr (index_pos n)).ne', EReal.coe_one]

end PositiveTest

theorem note_57 : Conv spikes ∧ limsup (weighted spikes) atTop = 1 := by
  constructor
  · apply of_summable
    have ho (n : ℕ) (hn : n ∉ Set.range dyad) : spikes n = 0 :=
      Set.indicator_of_notMem hn _
    apply (dyad_mono.injective.summable_iff ho).mp
    have hr := summable_geometric_of_lt_one (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)
      (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)
    have he (m : ℕ) : (spikes ∘ dyad) m = (Real.sqrt 2)⁻¹ ^ m := by
      rw [Function.comp_apply, spike_at, inv_pow, one_div]
      congr 1
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    rw [funext he]
    exact hr
  · apply le_antisymm
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      exact Eventually.of_forall fun n => by
        by_cases hn : n ∈ Set.range dyad
        · change ((Real.sqrt (index n) * spikes n : ℝ) : EReal) ≤ 1
          rw [spikes, Set.indicator_of_mem hn]
          exact (half_weight n).le
        · simp [weighted, spikes, Set.indicator_of_notMem hn]
    · refine le_limsup_of_frequently_le ?_
      rw [frequently_atTop]
      intro n
      refine ⟨dyad n, dyad_mono.id_le n, ?_⟩
      unfold weighted
      rw [spikes, Set.indicator_of_mem (Set.mem_range_self n)]
      exact (half_weight _).ge

abbrev SparseDyadicSquareRootExample := note_57

namespace PositiveTest

lemma contrasting_weights :
    ∃ a b : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ 0 ≤ b n) ∧ Conv a ∧ ¬ Conv b ∧
      limsup (weighted a) atTop = 1 ∧ limsup (weighted b) atTop = 1 := by
  refine ⟨spikes, fun n => 1 / Real.sqrt (index n),
    fun n => ⟨spike_nonneg n, by positivity⟩, note_57.1, half, note_57.2, ?_⟩
  rw [funext half_weight]
  exact tendsto_const_nhds.limsup_eq

end PositiveTest

theorem exercise_3_6_5_a :
    ∃ a b : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ 0 ≤ b n) ∧ Conv a ∧ ¬ Conv b ∧
      0 < limsup (weighted a) atTop ∧ 0 < limsup (weighted b) atTop := by
  obtain ⟨a, b, h, ha, hb, h1, h2⟩ := contrasting_weights
  exact ⟨a, b, h, ha, hb, by rw [h1]; exact zero_lt_one, by rw [h2]; exact zero_lt_one⟩

abbrev PositiveWeightedLimsupInconclusive := exercise_3_6_5_a

theorem exercise_3_6_5_b :
    ∃ a b : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ 0 ≤ b n) ∧ Conv a ∧ ¬ Conv b ∧
      limsup (weighted a) atTop < ⊤ ∧ limsup (weighted b) atTop < ⊤ := by
  obtain ⟨a, b, h, ha, hb, h1, h2⟩ := contrasting_weights
  refine ⟨a, b, h, ha, hb, ?_⟩
  rw [h1, h2]
  exact ⟨EReal.coe_lt_top 1, EReal.coe_lt_top 1⟩

abbrev FiniteWeightedLimsupInconclusive := exercise_3_6_5_b

theorem exercise_3_6_5_c {a : ℕ → ℝ} (_ha : ∀ n, 0 ≤ a n)
    (h : 0 < liminf (weighted a) atTop) : ¬ Conv a := by
  obtain ⟨c, hc, hlt⟩ := EReal.exists_between_coe_real h
  have hp : 0 < c := EReal.coe_lt_coe_iff.mp hc
  intro hs
  apply half
  refine p163_l39 ?_ (scale hs c⁻¹)
  filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
  have hcn : c < Real.sqrt (index n) * a n := EReal.coe_lt_coe_iff.mp hn
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_inv_mul, div_le_div_iff₀ (Real.sqrt_pos.mpr (index_pos n)) hp, one_mul,
    mul_comm]
  exact hcn.le

abbrev PositiveWeightedLiminfDivergence := @exercise_3_6_5_c

theorem exercise_3_6_5_d :
    ∃ a b : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ 0 ≤ b n) ∧ Conv a ∧ ¬ Conv b ∧
      liminf (weighted a) atTop < ⊤ ∧ liminf (weighted b) atTop < ⊤ := by
  obtain ⟨a, b, h, ha, hb, h1, h2⟩ := exercise_3_6_5_b
  exact ⟨a, b, h, ha, hb, lt_of_le_of_lt liminf_le_limsup h1,
    lt_of_le_of_lt liminf_le_limsup h2⟩

abbrev FiniteWeightedLiminfInconclusive := exercise_3_6_5_d

theorem exercise_3_6_6 :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Conv a ∧ ¬ Conv (fun n => Real.sqrt (a n)) := by
  refine ⟨fun n => 1 / index n ^ 2, fun n => by have := index_pos n; positivity, square, ?_⟩
  have he (n : ℕ) : Real.sqrt (1 / index n ^ 2) = 1 / index n := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (index_pos n).le]
  simp_rw [he]
  exact harmonic

abbrev SquareRootsCanDestroyConvergence := exercise_3_6_6

theorem exercise_3_6_7 :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n ∧ 0 < b n) ∧
      Tendsto (ratio a) atTop (𝓝 1) ∧ Tendsto (ratio b) atTop (𝓝 1) ∧ Conv a ∧ ¬ Conv b := by
  exact p170_l17

abbrev RatioTestBorderlineExamples := exercise_3_6_7

theorem exercise_3_6_8 :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n ∧ 0 < b n) ∧
      Tendsto (root a) atTop (𝓝 1) ∧ Tendsto (root b) atTop (𝓝 1) ∧ Conv a ∧ ¬ Conv b := by
  exact p172_l08

abbrev RootTestBorderlineExamples := exercise_3_6_8

namespace PositiveTest

def paired (a b : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then a * (a*b)^(n/2) else (a*b)^(n/2+1)

lemma paired_even (a b : ℝ) (m : ℕ) : paired a b (2*m) = a * (a*b)^m := by
  rw [paired, if_pos (show (2*m)%2 = 0 by omega), show (2*m)/2 = m by omega]

lemma paired_odd (a b : ℝ) (m : ℕ) : paired a b (2*m+1) = (a*b)^(m+1) := by
  rw [paired, if_neg (show (2*m+1)%2 ≠ 0 by omega), show (2*m+1)/2 = m by omega]

lemma paired_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 0 < paired a b n := by
  unfold paired
  split <;> positivity

lemma paired_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (root (paired a b)) atTop (𝓝 (Real.sqrt (a*b))) := by
  let r := Real.sqrt (a*b)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = a*b := Real.sq_sqrt (mul_pos ha hb).le
  let c (n : ℕ) : ℝ := if n % 2 = 0 then a / r else 1
  have hc (n : ℕ) : 0 < c n := by unfold c; split <;> positivity
  have he (n : ℕ) : paired a b n = c n * r^(n+1) := by
    unfold paired c
    split
    next h =>
      have he : r^n = (a*b)^(n/2) := by rw [← hr2, ← pow_mul, show 2 * (n/2) = n by omega]
      rw [pow_succ, he]
      field_simp
    next h =>
      rw [one_mul, show n+1 = 2 * (n/2+1) by omega, pow_mul, hr2]
  have hroot (n : ℕ) : root (paired a b) n = c n ^ (index n)⁻¹ * r := by
    rw [root, he, Real.mul_rpow (hc n).le (pow_pos hr _).le, pow_root hr.le]
  have hl : Tendsto (fun n => c n ^ (index n)⁻¹) atTop (𝓝 1) := by
    have h : Tendsto (fun n => (a/r) ^ (index n)⁻¹) atTop (𝓝 1) := by
      simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := a/r)).rpow index_inv
        (Or.inl (div_pos ha hr).ne')
    refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
    filter_upwards [h.eventually_mem hS] with n hn
    unfold c
    split
    · exact hn
    · rw [Real.one_rpow]
      exact mem_of_mem_nhds hS
  rw [funext hroot]
  simpa only [one_mul] using hl.mul_const r

end PositiveTest

theorem exercise_3_6_9 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (root (paired a b)) atTop (𝓝 (Real.sqrt (a*b))) ∧
    (∀ m, ratio (paired a b) (2*m) = b ∧ ratio (paired a b) (2*m+1) = a) ∧
    (∀ l, Tendsto (ratio (paired a b)) atTop (𝓝 l) ↔ a = l ∧ b = l) ∧
    (Conv (paired a b) ↔ a*b < 1) := by
  have hr := paired_root ha hb
  have he (m : ℕ) : ratio (paired a b) (2*m) = b ∧ ratio (paired a b) (2*m+1) = a := by
    constructor
    · rw [ratio, paired_odd, paired_even, pow_succ]
      field_simp
    · rw [ratio, paired_odd, show 2*m+1+1 = 2*(m+1) by omega, paired_even]
      field_simp
  have h0 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have h1 : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  refine ⟨hr, he, ?_, ?_⟩
  · intro l
    constructor
    · intro h
      have ht : Tendsto (fun _ : ℕ => a) atTop (𝓝 l) :=
        (h.comp h1).congr' (Eventually.of_forall fun n => (he n).2)
      have hu : Tendsto (fun _ : ℕ => b) atTop (𝓝 l) :=
        (h.comp h0).congr' (Eventually.of_forall fun n => (he n).1)
      exact ⟨tendsto_nhds_unique tendsto_const_nhds ht, tendsto_nhds_unique tendsto_const_nhds hu⟩
    · rintro ⟨ha', hb'⟩
      apply tendsto_nhds_of_eventually_eq
      refine Eventually.of_forall fun n => ?_
      by_cases hn : n % 2 = 0
      · have hn' := (he (n/2)).1
        rw [show 2*(n/2) = n by omega] at hn'
        exact hn'.trans hb'
      · have hn' := (he (n/2)).2
        rw [show 2*(n/2)+1 = n by omega] at hn'
        exact hn'.trans ha'
  · have hn (n : ℕ) := (paired_pos ha hb n).le
    constructor
    · intro h
      by_contra! hge
      have ht := (p162_l09 h).comp h1
      have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' ht fun n => by
        rw [Function.comp_apply, paired_odd]
        exact one_le_pow₀ hge
      exact zero_lt_one.not_ge hle
    · intro h
      exact theorem_3_30 hn hr ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using h))

abbrev AlternatingRatiosAndGeometricMean := @exercise_3_6_9

end

end Bruckner.ElementaryRealAnalysis.Chapter03
