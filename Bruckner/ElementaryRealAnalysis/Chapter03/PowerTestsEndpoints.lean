import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTests
import Mathlib.Analysis.PSeries
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §3.6, Exercise 25(h). Endpoint behavior for every finite positive radius. -/

noncomputable section

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset FormalMultilinearSeries
open scoped Topology NNReal ENNReal

abbrev PowerConditional (a : ℕ → ℝ) (x : ℝ) : Prop :=
  PowerConverges a x ∧ ¬ PowerAbsolutely a x

private def endpointCoeff (R : ℝ) (p : ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  u n / ((n : ℝ) + 1) ^ p / R ^ n

private theorem endpointRight {R : ℝ} (hR : 0 < R) (p : ℕ) (u : ℕ → ℝ) :
    PowerSeriesTerms (endpointCoeff R p u) R =
      fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p * u n := by
  funext n
  unfold PowerSeriesTerms p193_l22 endpointCoeff
  rw [div_mul_cancel₀ _ (pow_ne_zero n hR.ne'), one_div, div_eq_mul_inv, mul_comm]

private theorem endpointLeft {R : ℝ} (hR : 0 < R) (p : ℕ) (u : ℕ → ℝ) :
    PowerSeriesTerms (endpointCoeff R p u) (-R) =
      fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p * (u n * (-1) ^ n) := by
  funext n
  have h := congrFun (endpointRight hR p u) n
  change endpointCoeff R p u n * R ^ n = _ at h
  unfold PowerSeriesTerms p193_l22
  rw [neg_eq_neg_one_mul R, mul_pow, mul_left_comm, h]
  ring

private theorem endpointRadius {R : ℝ} (hR : 0 < R) (p : ℕ) {u : ℕ → ℝ}
    (hu : ∀ n, |u n| = 1) : PowerRadius (endpointCoeff R p u) = ENNReal.ofReal R := by
  have hnorm (n : ℕ) :
      ‖endpointCoeff R p u n‖ = 1 / ((n : ℝ) + 1) ^ p / R ^ n := by
    rw [endpointCoeff, Real.norm_eq_abs, abs_div, abs_div, hu,
      abs_of_pos (pow_pos (by positivity : 0 < (n : ℝ) + 1) p), abs_of_pos (pow_pos hR n)]
  have hlim : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ p * R) atTop (𝓝 R) := by
    simpa only [one_pow, one_mul] using (hlim.pow p).mul_const R
  rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
  apply ofScalars_radius_eq_of_tendsto ℝ (endpointCoeff R p u)
    (ne_of_gt (show 0 < (⟨R, hR.le⟩ : ℝ≥0) from hR))
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  have hs : 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by
    field_simp
  dsimp only
  rw [hnorm, hnorm, Nat.cast_succ, hs, div_pow, pow_succ R]
  field_simp

private theorem endpointAbsolute {R : ℝ} (hR : 0 < R) (p : ℕ) {u : ℕ → ℝ}
    (hu : ∀ n, |u n| = 1) : PowerAbsolutely (endpointCoeff R p u) R ↔ 1 < p := by
  unfold PowerAbsolutely
  rw [endpointRight hR]
  have he (n : ℕ) :
      |1 / ((n : ℝ) + 1) ^ p * u n| = 1 / ((n : ℝ) + 1) ^ p := by
    rw [abs_mul, hu, mul_one, abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 1) ^ p)]
  simp only [he]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ p) 1).trans
      Real.summable_one_div_nat_pow

private theorem absoluteReflection (a : ℕ → ℝ) (x : ℝ) :
    PowerAbsolutely a (-x) ↔ PowerAbsolutely a x := by
  exact ⟨fun h => exercise_3_6_25_a h (by simp), fun h => exercise_3_6_25_a h (by simp)⟩

private theorem harmonicSigns {u : ℕ → ℝ} {C : ℝ}
    (hu : ∀ n, ‖∑ k ∈ range n, u k‖ ≤ C) :
    ∃ s, OrderedSum (fun n => 1 / ((n : ℝ) + 1) * u n) s := by
  have hm : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)
  simpa only [smul_eq_mul] using cauchySeq_tendsto_of_complete
    (hm.cauchySeq_series_mul_of_tendsto_zero_of_bounded
      tendsto_one_div_add_atTop_nhds_zero_nat hu)

private theorem harmonicDiverges :
    ¬ ∃ s, OrderedSum (fun n => 1 / ((n : ℝ) + 1)) s := by
  rintro ⟨s, hs⟩
  exact not_tendsto_atTop_of_tendsto_nhds hs Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Consecutive pairs cancel the next pair. Comparing a prefix with the same
prefix shifted by two leaves just the first two and last two signs. -/
private theorem pairedSignBound {u : ℕ → ℝ} (hu : ∀ n, |u n| = 1)
    (hp : ∀ n, u (n + 2) = -u n) (n : ℕ) : ‖∑ k ∈ range n, u k‖ ≤ 2 := by
  have h (k : ℕ) : -1 ≤ u k ∧ u k ≤ 1 := abs_le.mp (hu k).le
  have he : ∑ k ∈ range (n + 2), u k = u 0 + u 1 - ∑ k ∈ range n, u k := by
    rw [Nat.add_comm n 2, sum_range_add]
    have hs (k : ℕ) : u (2 + k) = -u k := by rw [Nat.add_comm, hp]
    rw [sum_range_succ u 1, sum_range_one]
    simp only [hs, sum_neg_distrib, sub_eq_add_neg]
  rw [sum_range_succ, sum_range_succ] at he
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h 0, h 1, h n, h (n + 1)]

private theorem unitSignsDiverge {u : ℕ → ℝ} (hu : ∀ n, |u n| = 1) :
    ¬ ∃ s, OrderedSum u s := by
  rintro ⟨s, hs⟩
  have ht : Tendsto u atTop (𝓝 0) := by
    simpa only [sum_range_succ, add_sub_cancel_left, sub_self] using
      (Tendsto.sub ((p143_l06 u s).mp hs) hs)
  have h : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [hu, abs_zero] using ht.abs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

theorem exercise_3_6_25_h (R : ℝ) (hR : 0 < R) :
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ PowerAbsolutely a (-R) ∧ PowerAbsolutely a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ ¬ PowerConverges a (-R) ∧ PowerConditional a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ PowerConditional a (-R) ∧ ¬ PowerConverges a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ PowerConditional a (-R) ∧ PowerConditional a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ ¬ PowerConverges a (-R) ∧ ¬ PowerConverges a R) := by
  let u : ℕ → ℝ := fun _ => 1
  let v : ℕ → ℝ := fun n => (-1) ^ n
  let w : ℕ → ℝ := fun n => (-1) ^ (n / 2)
  have hu : ∀ n, |u n| = 1 := fun _ => abs_one
  have hv : ∀ n, |v n| = 1 := fun n => abs_neg_one_pow n
  have hw : ∀ n, |w n| = 1 := fun n => abs_neg_one_pow (n / 2)
  have hw' (n : ℕ) : w (n + 2) = -w n := by
    unfold w
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ, mul_neg_one]
  have hsq (n : ℕ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hcond {z : ℕ → ℝ} (hz : ∀ n, |z n| = 1) :
      ¬ PowerAbsolutely (endpointCoeff R 1 z) R :=
    fun h => lt_irrefl 1 ((endpointAbsolute hR 1 hz).mp h)
  have halt := harmonicSigns norm_sum_neg_one_pow_le
  refine ⟨⟨endpointCoeff R 2 u, endpointRadius hR 2 hu, ?_⟩,
    ⟨endpointCoeff R 1 v, endpointRadius hR 1 hv, ?_, ?_, hcond hv⟩,
    ⟨endpointCoeff R 1 u, endpointRadius hR 1 hu, ⟨?_, mt (absoluteReflection _ _).mp
      (hcond hu)⟩, ?_⟩,
    ⟨endpointCoeff R 1 w, endpointRadius hR 1 hw, ⟨?_, mt (absoluteReflection _ _).mp
      (hcond hw)⟩, ?_, hcond hw⟩,
    ⟨endpointCoeff R 0 u, endpointRadius hR 0 hu, ?_, ?_⟩⟩
  · have h := (endpointAbsolute hR 2 hu).mpr (by decide)
    exact ⟨(absoluteReflection _ _).mpr h, h⟩
  · unfold PowerConverges
    rw [endpointLeft hR]
    simpa only [v, hsq, pow_one, mul_one] using harmonicDiverges
  · unfold PowerConverges
    rw [endpointRight hR]
    simpa only [v, pow_one] using halt
  · unfold PowerConverges
    rw [endpointLeft hR]
    simpa only [u, pow_one, one_mul] using halt
  · unfold PowerConverges
    rw [endpointRight hR]
    simpa only [u, pow_one, mul_one] using harmonicDiverges
  · have hpaired : ∀ n, ‖∑ k ∈ range n, w k * (-1 : ℝ) ^ k‖ ≤ 2 := by
      refine pairedSignBound (u := fun n => w n * (-1 : ℝ) ^ n) ?_ ?_
      · intro n
        rw [abs_mul, hw, abs_neg_one_pow, mul_one]
      · intro n
        rw [hw', pow_add, neg_one_sq, mul_one, neg_mul]
    unfold PowerConverges
    rw [endpointLeft hR]
    simpa only [pow_one] using harmonicSigns hpaired
  · unfold PowerConverges
    rw [endpointRight hR]
    simpa only [pow_one] using harmonicSigns (pairedSignBound hw hw')
  · unfold PowerConverges
    rw [endpointLeft hR]
    simpa only [u, v, pow_zero, div_one, one_mul] using unitSignsDiverge hv
  · unfold PowerConverges
    rw [endpointRight hR]
    simpa only [u, pow_zero, div_one, one_mul] using unitSignsDiverge hu

abbrev FivePowerEndpointExamples := exercise_3_6_25_h

theorem exercise_3_6_25_h_cases (a : ℕ → ℝ) (R : ℝ) :
    (PowerAbsolutely a (-R) ∧ PowerAbsolutely a R) ∨
    (¬ PowerConverges a (-R) ∧ PowerConditional a R) ∨
    (PowerConditional a (-R) ∧ ¬ PowerConverges a R) ∨
    (PowerConditional a (-R) ∧ PowerConditional a R) ∨
    (¬ PowerConverges a (-R) ∧ ¬ PowerConverges a R) := by
  by_cases ha : PowerAbsolutely a R
  · exact Or.inl ⟨(absoluteReflection _ _).mpr ha, ha⟩
  have hb := mt (absoluteReflection a R).mp ha
  by_cases hl : PowerConverges a (-R)
  · by_cases hr : PowerConverges a R
    · exact Or.inr (.inr (.inr (.inl ⟨⟨hl, hb⟩, hr, ha⟩)))
    · exact Or.inr (.inr (.inl ⟨⟨hl, hb⟩, hr⟩))
  · by_cases hr : PowerConverges a R
    · exact Or.inr (.inl ⟨hl, hr, ha⟩)
    · exact Or.inr (.inr (.inr (.inr ⟨hl, hr⟩)))

abbrev ExhaustivePowerEndpointCases := exercise_3_6_25_h_cases

theorem exercise_3_6_25_h_extremes (a : ℕ → ℝ) :
    (PowerRadius a = 0 → ∀ x, (PowerConverges a x ↔ x = 0) ∧
      (PowerAbsolutely a x ↔ x = 0)) ∧
    (PowerRadius a = ⊤ → ∀ x, PowerAbsolutely a x) := by
  constructor
  · intro hR x
    have h0 : PowerAbsolutely a 0 := by
      apply summable_of_ne_finset_zero (s := range 1)
      intro k hk
      have hk' : k ≠ 0 := by simpa using hk
      simp [PowerSeriesTerms, p193_l22, zero_pow hk']
    have hx : PowerConverges a x → x = 0 := by
      intro h
      by_contra hn
      have hpos := ENNReal.ofReal_pos.mpr (abs_pos.mpr hn)
      exact hpos.not_ge (h.le_radius.trans_eq hR)
    exact ⟨⟨hx, fun h => h.symm ▸ h0.converges⟩,
      ⟨fun h => hx h.converges, fun h => h.symm ▸ h0⟩⟩
  · intro hR x
    exact powerAbsoluteInside (by rw [hR]; exact ENNReal.ofReal_lt_top)

abbrev DegeneratePowerEndpointCases := exercise_3_6_25_h_extremes

private theorem complexRealPoint (a : ℕ → ℝ) (x : ℝ) :
    ComplexPowerConverges (fun n => (a n : ℂ)) x ↔ PowerConverges a x := by
  have he (n : ℕ) : ∑ k ∈ range n, (a k : ℂ) * (x : ℂ) ^ k =
      ((∑ k ∈ range n, PowerSeriesTerms a x k : ℝ) : ℂ) := by
    simp only [PowerSeriesTerms, p193_l22, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  unfold ComplexPowerConverges
  simp only [he]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.re, ?_⟩
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto s).comp hs
  · rintro ⟨s, hs⟩
    exact ⟨(s : ℂ), Tendsto.ofReal hs⟩

theorem p193_l45_counterexample :
    ∃ a : ℕ → ℂ, ComplexPowerConverges a 1 ∧ ¬ ComplexPowerConverges a (-1) := by
  obtain ⟨a, _, hl, hr⟩ := (exercise_3_6_25_h 1 zero_lt_one).2.1
  refine ⟨fun n => (a n : ℂ), ?_, ?_⟩
  · simpa only [Complex.ofReal_one] using (complexRealPoint a 1).mpr hr.1
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one] using mt (complexRealPoint a (-1)).mp hl

abbrev ComplexPowerBoundaryNotRadial := p193_l45_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter03
