import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTests
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! §3.6.11 and the borderline of §3.6.10. The zero logarithm at index one
is omitted whenever it would appear in a denominator in a book series. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Real Filter Finset Advanced
open scoped Topology

noncomputable section

namespace Advanced

abbrev logWeight (k : ℕ) := index k * log (index k)
abbrev logStep (k : ℕ) := log (1 + 1 / index k)
abbrev logTerm (p k : ℕ) := 1 / ((k : ℝ) * log (k : ℝ) ^ p)

lemma one_lt_index : ∀ᶠ k in atTop, 1 < index k := index_top.eventually (eventually_gt_atTop 1)

lemma log_index_step (k : ℕ) : log (index (k + 1)) = log (index k) + logStep k := by
  have hk := index_pos k
  have hh : 0 < 1 + 1 / index k := by positivity
  rw [index_succ, show index k + 1 = index k * (1 + 1 / index k) by field_simp,
    log_mul hk.ne' hh.ne', logStep]

lemma log_step_zero : Tendsto logStep atTop (𝓝 0) := by
  have ht := (index_top.const_div_atTop 1).const_add 1
  unfold logStep
  simpa using ht.log (by norm_num)

lemma log_series (p : ℕ) : Summable (logTerm p) ↔ 1 < p := by
  have hn (k : ℕ) : 0 ≤ logTerm p k :=
    one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (log_natCast_nonneg _) _))
  have hm : ∀ᶠ k in atTop, logTerm p (k + 1) ≤ logTerm p k := by
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
    have hl := log_pos hk'
    have hk0 : 0 < (k : ℝ) := by linarith
    have hle : (k : ℝ) ≤ ↑(k + 1) := by exact_mod_cast Nat.le_succ k
    apply one_div_le_one_div_of_le (mul_pos hk0 (pow_pos hl _))
    exact mul_le_mul hle (pow_le_pow_left₀ hl.le (log_le_log hk0 hle) p)
      (pow_nonneg hl.le _) (Nat.cast_nonneg _)
  rw [← summable_condensed_iff_of_eventually_nonneg (f := logTerm p) (Eventually.of_forall hn) hm]
  have he (k : ℕ) : (2 : ℝ) ^ k * logTerm p (2 ^ k) =
      (1 / (k : ℝ) ^ p) / log 2 ^ p := by
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    simp only [logTerm, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_pow]
    rw [mul_one_div, div_mul_eq_div_div, div_self h2, div_div]
  simp_rw [he]
  rw [summable_div_const_iff (pow_ne_zero p (log_pos (by norm_num : (1 : ℝ) < 2)).ne'),
    Real.summable_one_div_nat_pow]

lemma log_index_top : Tendsto (fun k => log (index k)) atTop atTop :=
  tendsto_log_atTop.comp index_top

end Advanced

theorem p182_l25 :
    Tendsto (fun k => log (index k) / index k) atTop (𝓝 0) ∧
    Tendsto (fun k => index (k + 1) * logStep k) atTop (𝓝 1) := by
  refine ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp index_top, ?_⟩
  have h : Tendsto (fun k => index k * logStep k) atTop (𝓝 1) :=
    (tendsto_mul_log_one_add_div_atTop 1).comp index_top
  simpa only [index_succ, add_mul, one_mul, add_zero] using h.add log_step_zero

abbrev LogarithmicWeightLimits := p182_l25

theorem p182_l29 : ¬ ∃ s, OrderedSum (fun k => 1 / (index (k + 1) * log (index (k + 1)))) s := by
  have hn (k : ℕ) : 0 ≤ 1 / (index (k + 1) * log (index (k + 1))) := by
    have hk : 1 < index (k + 1) := by rw [index_succ]; linarith [index_pos k]
    exact (one_div_pos.mpr (mul_pos (index_pos _) (log_pos hk))).le
  rw [nonneg_iff hn]
  intro h
  have hs : Summable (logTerm 1) := by
    apply (summable_nat_add_iff 2).mp
    have he (k : ℕ) : ((k + 2 : ℕ) : ℝ) = index (k + 1) := by
      rw [show k + 2 = k + 1 + 1 by omega, Nat.cast_add, Nat.cast_one, index]
    simpa only [logTerm, pow_one, he] using h
  exact (lt_irrefl 1) ((log_series 1).mp hs)

abbrev DivergentLogarithmicHarmonicSeries := p182_l29

theorem p182_l04 {a : ℕ → ℝ}
    (h : Tendsto (fun k => (raabe a k - 1) * log (index k)) atTop (𝓝 0)) :
    Tendsto (kummer a logWeight) atTop (𝓝 (-1)) := by
  have ht := h.sub p182_l25.2
  rw [zero_sub] at ht
  apply ht.congr'
  filter_upwards with k
  simp only [kummer, logWeight, raabe, log_index_step]
  rw [index_succ]
  ring

abbrev CriticalLogarithmicKummerLimit := @p182_l04

namespace Advanced

lemma gauss_aux {a : ℕ → ℝ} {l : ℝ} (ha : ∀ k, 0 < a k)
    (hr : Tendsto (raabe a) atTop (𝓝 l))
    (he : Tendsto (fun k => (raabe a k - l) * log (index k)) atTop (𝓝 0)) :
    (∃ s, OrderedSum a s) ↔ 1 < l := by
  refine ⟨fun hs => ?_, (theorem_3_39 ha hr).1⟩
  rcases lt_trichotomy 1 l with hl | hl | hl
  · exact hl
  · subst l
    have hn : ∀ k, 0 ≤ logWeight k := fun k =>
      mul_nonneg (index_pos k).le (log_nonneg (by unfold index; simp))
    have hp : ∀ᶠ k in atTop, 0 < logWeight k :=
      one_lt_index.mono fun k hk => mul_pos (index_pos k) (log_pos hk)
    have hd : ¬ ∃ s, OrderedSum (fun k => 1 / logWeight k) s := by
      rw [theorem_3_11 _ 1]
      simpa only [logWeight, Nat.add_comm 1] using p182_l29
    exact (kummer_diverges ha hn hp ((p182_l04 he).eventually_le_const (by norm_num)) hd hs).elim
  · exact ((theorem_3_39 ha hr).2 hl hs).elim

end Advanced

theorem p181_l12 {a φ : ℕ → ℝ} {l M : ℝ} (hb : ∀ᶠ k in atTop, |φ k| ≤ M)
    (h : ∀ᶠ k in atTop, a k / a (k + 1) = 1 + l / index k + φ k / index k ^ 2) :
    Tendsto (raabe a) atTop (𝓝 l) ∧
    Tendsto (fun k => (raabe a k - l) * log (index k)) atTop (𝓝 0) := by
  have e : ∀ᶠ k in atTop, raabe a k = l + φ k * (index k)⁻¹ := by
    filter_upwards [h] with k hk
    have hp := index_pos k
    rw [raabe, hk]
    field_simp
    ring
  constructor
  · have ht := (bdd_le_mul_tendsto_zero' M hb index_top.inv_tendsto_atTop).const_add l
    rw [add_zero] at ht
    exact ht.congr' (e.mono fun _ hk => hk.symm)
  · apply (bdd_le_mul_tendsto_zero' M hb p182_l25.1).congr'
    filter_upwards [e] with k hk
    rw [hk]
    ring

abbrev GaussExpansionGivesRaabeLimit := @p181_l12

theorem theorem_3_41 {a φ : ℕ → ℝ} {l M : ℝ} (ha : ∀ k, 0 < a k)
    (hb : ∀ᶠ k in atTop, |φ k| ≤ M)
    (h : ∀ᶠ k in atTop, a k / a (k + 1) = 1 + l / index k + φ k / index k ^ 2) :
    (∃ s, OrderedSum a s) ↔ 1 < l := by
  exact gauss_aux ha (p181_l12 hb h).1 (p181_l12 hb h).2

abbrev GaussRatioTest := @theorem_3_41

theorem p183_l05_counterexample :
    let r : ℝ := 2
    let l : ℝ := 1
    let k : ℝ := 1
    r ≠ 1 + l / k + k ^ 2 * (r - 1 + l / k) / k ^ 2 := by
  norm_num

abbrev GaussPrintedRemainderSignObstruction := p183_l05_counterexample

theorem p183_l05_corrected (a : ℕ → ℝ) (l : ℝ) (k : ℕ) :
    let φ := index k ^ 2 * (a k / a (k + 1) - 1 - l / index k)
    a k / a (k + 1) = 1 + l / index k + φ / index k ^ 2 := by
  have hp := index_pos k
  dsimp only
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')]
  ring

abbrev GaussCorrectedRemainder := p183_l05_corrected

theorem p183_l14 {a φ : ℕ → ℝ} {l M : ℝ} (ha : ∀ k, 0 < a k)
    (hb : ∀ᶠ k in atTop, |φ k| ≤ M)
    (h : ∀ᶠ k in atTop, ratio a k = 1 - l / index k + φ k / index k ^ 2) :
    (∃ s, OrderedSum a s) ↔ 1 < l := by
  let v (k : ℕ) := index k * (1 - ratio a k)
  have e : ∀ᶠ k in atTop, v k = l - φ k * (index k)⁻¹ := by
    filter_upwards [h] with k hk
    have hp := index_pos k
    unfold v
    rw [hk]
    field_simp
    ring
  have hv : Tendsto v atTop (𝓝 l) := by
    have ht := (bdd_le_mul_tendsto_zero' M hb index_top.inv_tendsto_atTop).const_sub l
    rw [sub_zero] at ht
    exact ht.congr' (e.mono fun _ hk => hk.symm)
  have hr : Tendsto (ratio a) atTop (𝓝 1) := by
    have ht := (hv.div_atTop index_top).const_sub 1
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards with k
    unfold v
    rw [mul_div_cancel_left₀ _ (index_pos k).ne', sub_sub_cancel]
  have hr' (k : ℕ) : v k / ratio a k = raabe a k := by
    have hp := ha k
    have hq := ha (k + 1)
    unfold v raabe ratio
    field_simp
  have hR : Tendsto (raabe a) atTop (𝓝 l) := by
    have ht := hv.div hr one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    exact Eventually.of_forall hr'
  apply gauss_aux ha hR
  have ht := (((hv.mul p182_l25.1).const_mul l).sub
    (bdd_le_mul_tendsto_zero' M hb p182_l25.1)).div hr one_ne_zero
  simp only [mul_zero, sub_zero, div_one] at ht
  apply ht.congr'
  filter_upwards [e] with k hk
  simp only [Pi.div_apply]
  have hp := index_pos k
  have hq : 0 < ratio a k := div_pos (ha _) (ha _)
  have hv' : v k / index k = 1 - ratio a k := mul_div_cancel_left₀ _ hp.ne'
  have hid : l * (v k * (log (index k) / index k)) - φ k * (log (index k) / index k) =
      (v k - l * ratio a k) * log (index k) := by
    calc
      _ = (l * (v k / index k) - φ k * (index k)⁻¹) * log (index k) := by ring
      _ = _ := by rw [hv', hk]; ring
  rw [← hr', hid]
  generalize ratio a k = q at hq ⊢
  field_simp

abbrev GaussForwardRatioTest := @p183_l14

theorem theorem_3_39_boundary :
    (∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ Tendsto (raabe a) atTop (𝓝 1) ∧
      ∃ x, OrderedSum a x) ∧
    (∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto (raabe b) atTop (𝓝 1) ∧
      ¬ ∃ x, OrderedSum b x) := by
  let a (k : ℕ) := if k = 0 then (1 : ℝ) else logTerm 2 (k + 1)
  have ha (k : ℕ) : 0 < a k := by
    by_cases hk : k = 0
    · simp [a, hk]
    have h1 : 1 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 1 by omega)
    have hl := log_pos h1
    simp only [a, if_neg hk, logTerm]
    positivity
  have hs : Summable a := by
    have ht := (summable_nat_add_iff 1).mpr ((log_series 2).mpr (by norm_num))
    apply ht.congr_atTop
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [a, if_neg hk.ne']
  have hr : Tendsto (raabe a) atTop (𝓝 1) := by
    have ht := ((p182_l25.2.div_atTop log_index_top).mul
      ((log_step_zero.div_atTop log_index_top).const_add 2)).const_add 1
    rw [zero_mul, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0, one_lt_index] with k hk hk'
    have h1 := index_pos k
    have h2 := index_pos (k + 1)
    have hl := log_pos hk'
    have hm : 0 < log (index (k + 1)) := log_pos (by rw [index_succ]; linarith)
    have hstep : logStep k = log (index (k + 1)) - log (index k) := by
      rw [log_index_step]; ring
    have hk1 : a k = 1 / (index k * log (index k) ^ 2) := by simp [a, hk.ne', logTerm, index]
    have hk2 : a (k + 1) = 1 / (index (k + 1) * log (index (k + 1)) ^ 2) := by
      simp [a, logTerm, index]
    rw [raabe, hk1, hk2, hstep]
    field_simp
    rw [index_succ]
    push_cast
    ring
  refine ⟨⟨a, ha, hr, _, hs.hasSum.tendsto_sum_nat⟩,
    ⟨fun n => 1 / index n, fun n => one_div_pos.mpr (index_pos n), ?_, harmonic⟩⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have hp := index_pos n
  rw [raabe, index_succ]
  field_simp
  ring

abbrev RaabeBoundaryWitnesses := theorem_3_39_boundary

end

end Bruckner.ElementaryRealAnalysis.Chapter03
