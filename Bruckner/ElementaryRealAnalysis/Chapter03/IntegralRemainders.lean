import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith

/-! Exercises 3.6.21–23. The improper integral is a limit in the real upper endpoint. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section

private def discrepancy (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, f (1 + k)) - ∫ t in (1 : ℝ)..1 + n, f t

private theorem rayIntegrable {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1))
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.mono (fun _ hx => ha.trans hx.1)

private theorem discrepancyStrict {f : ℝ → ℝ} (hf : StrictAntiOn f (Ici 1)) :
    StrictMono (discrepancy f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let x : ℝ := 1 + n
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hx' : x < x + 1 := lt_add_one _
  have hi := rayIntegrable hf.antitoneOn hx hx'.le
  have hp : 0 < ∫ t in x..x + 1, f x - f t := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_const.sub hi) _ hx'
    exact fun t ht => sub_pos.mpr (hf hx (hx.trans ht.1.le) ht.1)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hp
  unfold discrepancy
  rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc (1 : ℝ) (n : ℝ),
    ← intervalIntegral.integral_add_adjacent_intervals (rayIntegrable hf.antitoneOn le_rfl hx) hi]
  dsimp only [x] at hp
  linarith

private theorem discrepancyBounds {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1))
    (hp : ∀ x ∈ Ici (1 : ℝ), 0 ≤ f x) (n : ℕ) :
    discrepancy f n ∈ Icc 0 (f 1) := by
  have hm : AntitoneOn f (Icc 1 (1 + (n : ℝ))) := hf.mono Icc_subset_Ici_self
  have he := Finset.sum_range_sub' (fun k : ℕ => f (1 + k)) n
  rw [Finset.sum_sub_distrib, Nat.cast_zero, add_zero] at he
  have hn := hp (1 + n) (show (1 : ℝ) ≤ 1 + n from le_add_of_nonneg_right (Nat.cast_nonneg n))
  exact ⟨sub_nonneg.mpr hm.integral_le_sum, by
    unfold discrepancy
    linarith [hm.sum_le_integral]⟩

private theorem sampleLimit {F : ℝ → ℝ} (hm : MonotoneOn F (Ici 1)) (L : ℝ) :
    Tendsto (fun n : ℕ => F (1 + n)) atTop (𝓝 L) ↔ Tendsto F atTop (𝓝 L) := by
  have hs : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  refine ⟨fun h => tendsto_order.mpr ⟨?_, ?_⟩, fun h => h.comp hs⟩
  · intro a ha
    obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds ha)).exists
    have hn' : 1 ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact (eventually_ge_atTop (1 + (n : ℝ))).mono fun x hx =>
      lt_of_lt_of_le hn (hm hn' (hn'.trans hx) hx)
  · intro b hb
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    apply lt_of_le_of_lt _ hb
    exact ge_of_tendsto h ((hs.eventually (eventually_ge_atTop x)).mono
      fun n hn => hm hx (hx.trans hn) hn)

theorem exercise_3_6_21 (f : ℝ → ℝ) (hf : StrictAntiOn f (Ici 1))
    (hp : ∀ x ∈ Ici (1 : ℝ), 0 ≤ f x) :
    let e := fun n : ℕ => (∑ k ∈ Finset.range n, f (1 + k)) - ∫ t in (1 : ℝ)..1 + n, f t
    StrictMono e ∧ (∀ n, e n ∈ Icc 0 (f 1)) ∧
      ∃ δ ∈ Icc 0 (f 1), Tendsto e atTop (𝓝 δ) ∧
        ∀ s, OrderedSum (fun k => f (1 + k)) s ↔
          Tendsto (fun x => ∫ t in (1 : ℝ)..x, f t) atTop (𝓝 (s - δ)) := by
  intro e
  have hm : StrictMono e := discrepancyStrict hf
  have hb : ∀ n, e n ∈ Icc 0 (f 1) := discrepancyBounds hf.antitoneOn hp
  have ht := tendsto_atTop_ciSup hm.monotone
    (show BddAbove (range e) from ⟨f 1, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩)
  refine ⟨hm, hb, _, isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hb), ht, fun s => ?_⟩
  have hi : MonotoneOn (fun x => ∫ t in (1 : ℝ)..x, f t) (Ici 1) := by
    intro a ha b _ hab
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (rayIntegrable hf.antitoneOn le_rfl ha) (rayIntegrable hf.antitoneOn ha hab)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun t ht =>
      hp t (le_trans ha ht.1))
  rw [← sampleLimit hi]
  constructor
  · intro h
    simpa only [e, sub_sub_cancel] using h.sub ht
  · intro h
    have hl := h.add ht
    rw [sub_add_cancel] at hl
    apply hl.congr'
    exact Eventually.of_forall fun n => by dsimp only [e]; ring

abbrev StrictIntegralTestDiscrepancy := exercise_3_6_21

theorem exercise_3_6_22 :
    (1 / 2 : ℝ) < eulerMascheroniConstant ∧ eulerMascheroniConstant < 1 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) -
        ∫ x in (1 : ℝ)..(n : ℝ) + 1, 1 / x) atTop (𝓝 eulerMascheroniConstant) := by
  refine ⟨one_half_lt_eulerMascheroniConstant,
    eulerMascheroniConstant_lt_two_thirds.trans (by norm_num), ?_⟩
  apply tendsto_harmonic_sub_log_add_one.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [p128_l64, integral_one_div_of_pos zero_lt_one (by positivity), div_one]

abbrev HarmonicIntegralErrorLimit := exercise_3_6_22

theorem exercise_3_6_23 :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, 1 / (((n + k : ℕ) : ℝ) + 1))
      atTop (𝓝 (log 2)) := by
  have hd : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have h := (tendsto_harmonic_sub_log.comp hd).sub tendsto_harmonic_sub_log
  have hl := h.add (tendsto_const_nhds (x := log 2))
  rw [sub_self, zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, p128_l64, Finset.sum_range_add]
  rw [show ((n + n : ℕ) : ℝ) = 2 * (n : ℝ) by rw [Nat.cast_add, two_mul],
    Real.log_mul two_ne_zero (by positivity)]
  ring

abbrev HarmonicDoublingLimit := exercise_3_6_23

end

end Bruckner.ElementaryRealAnalysis.Chapter03
