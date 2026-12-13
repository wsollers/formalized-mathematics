import Bruckner.ElementaryRealAnalysis.Chapter02.Boundedness
import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Mathlib.Analysis.SpecificLimits.Normed

/-! §10.2, Exercises 9–13 and 15 (PDF 623). Test the extended radius at finite
nonnegative points, without requiring a limit of the coefficient roots. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter FormalMultilinearSeries
open Chapter03 (PowerAbsolutely)
open scoped NNReal ENNReal Topology

private theorem radialSummable {a : ℕ → ℝ} {r : ℝ≥0} (h : (r : ℝ≥0∞) < SeriesRadius a) :
    Summable fun k => |a k| * (r : ℝ) ^ k := by
  simpa only [ofScalars_norm, Real.norm_eq_abs] using (ofScalars ℝ a).summable_norm_mul_pow h

private theorem radialLowerBound {a : ℕ → ℝ} {r : ℝ≥0}
    (h : Summable fun k => |a k| * (r : ℝ) ^ k) : (r : ℝ≥0∞) ≤ SeriesRadius a := by
  apply (ofScalars ℝ a).le_radius_of_summable
  simpa only [ofScalars_norm, Real.norm_eq_abs] using h

theorem exercise_10_2_11 (a b : ℕ → ℝ) (h : ∀ᶠ k in atTop, |a k| ≤ |b k|) :
    SeriesRadius b ≤ SeriesRadius a := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  apply radialLowerBound
  refine Summable.of_norm_bounded_eventually_nat (radialSummable hr) ?_
  filter_upwards [h] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg r.coe_nonneg _))]
  exact mul_le_mul_of_nonneg_right hk (pow_nonneg r.coe_nonneg _)

abbrev EventualCoefficientDominationReversesRadii := exercise_10_2_11

private theorem radiusMulIndex (a : ℕ → ℝ) :
    SeriesRadius (fun k => (k : ℝ) * a k) = SeriesRadius a := by
  apply le_antisymm
  · apply exercise_10_2_11
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hk)
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    obtain ⟨q, hq, C, hC, hb⟩ := (ofScalars ℝ a).norm_mul_pow_le_mul_pow_of_lt_radius hr
    simp only [ofScalars_norm, Real.norm_eq_abs] at hb
    have hsmall : ∀ᶠ k : ℕ in atTop, (k : ℝ) * q ^ k < 1 :=
      (tendsto_self_mul_const_pow_of_lt_one hq.1.le hq.2).eventually (gt_mem_nhds zero_lt_one)
    apply (ofScalars ℝ (fun k => (k : ℝ) * a k)).le_radius_of_eventually_le C
    filter_upwards [hsmall] with k hk
    rw [ofScalars_norm, Real.norm_eq_abs, abs_mul, Nat.abs_cast, mul_assoc]
    calc
      _ ≤ (k : ℝ) * (C * q ^ k) := mul_le_mul_of_nonneg_left (hb k) (Nat.cast_nonneg _)
      _ = C * ((k : ℝ) * q ^ k) := mul_left_comm _ _ _
      _ ≤ C := mul_le_of_le_one_right hC.le hk.le

/-- The inverse weight gives constant coefficient zero, so its series starts at one. -/
theorem exercise_10_2_9 (a : ℕ → ℝ) :
    SeriesRadius (fun k => (k : ℝ) * a k) = SeriesRadius a ∧
    SeriesRadius (fun k => (k : ℝ)⁻¹ * a k) = SeriesRadius a := by
  refine ⟨radiusMulIndex a, ?_⟩
  rw [← radiusMulIndex (fun k => (k : ℝ)⁻¹ * a k)]
  have h : ∀ᶠ k : ℕ in atTop, (k : ℝ) * ((k : ℝ)⁻¹ * a k) = a k := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hk.ne') _
  apply le_antisymm <;> apply exercise_10_2_11
  · filter_upwards [h] with k hk
    exact (congrArg abs hk).ge
  · filter_upwards [h] with k hk
    exact (congrArg abs hk).le

abbrev IndexAndReciprocalIndexPreserveRadius := exercise_10_2_9

theorem exercise_10_2_10 (a : ℕ → ℝ) (ha : Chapter02.BoundedRealSequence a) :
    1 ≤ SeriesRadius a := by
  obtain ⟨M, hM⟩ := (Chapter02.p071_l28 a).mp ha
  refine (ofScalars ℝ a).le_radius_of_bound M (r := 1) ?_
  intro k
  simpa only [ofScalars_norm, Real.norm_eq_abs, NNReal.coe_one, one_pow, mul_one] using hM k

abbrev BoundedCoefficientsGiveRadiusAtLeastOne := exercise_10_2_10

/-- Put the coefficient `a k` at exponent `e k` for injective `e`, and zero elsewhere. -/
abbrev SparseCoefficients (e : ℕ → ℕ) (a : ℕ → ℝ) : ℕ → ℝ := Function.extend e a 0

private theorem sparseSummable {e : ℕ → ℕ} (he : Function.Injective e)
    (a : ℕ → ℝ) (r : ℝ≥0) :
    (Summable fun n => |SparseCoefficients e a n| * (r : ℝ) ^ n) ↔
      Summable fun k => |a k| * (r : ℝ) ^ e k := by
  have h := he.summable_iff (f := fun n => |SparseCoefficients e a n| * (r : ℝ) ^ n) (by
    intro n hn
    rw [SparseCoefficients, Function.extend_apply' (f := e) a (0 : ℕ → ℝ) n hn]
    simp)
  simpa only [Function.comp_def, SparseCoefficients, he.extend_apply] using h.symm

theorem exercise_10_2_12 (a : ℕ → ℝ) :
    SeriesRadius (SparseCoefficients (fun k => 2 * k) a) = SeriesRadius a ^ (1 / 2 : ℝ) := by
  have hd (r : ℝ≥0) :
      (Summable fun n => |SparseCoefficients (fun k => 2 * k) a n| * (r : ℝ) ^ n) ↔
        Summable fun k => |a k| * ((r ^ 2 : ℝ≥0) : ℝ) ^ k := by
    simpa only [pow_mul, NNReal.coe_pow] using
      sparseSummable (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)) a r
  have hsq : (SeriesRadius a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = SeriesRadius a := by
    simpa only [one_div, Nat.cast_ofNat] using
      ENNReal.rpow_inv_natCast_pow (n := 2) two_ne_zero (SeriesRadius a)
  apply le_antisymm <;> apply ENNReal.le_of_forall_nnreal_lt <;> intro r hr
  · rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, hsq, ← ENNReal.coe_pow]
    exact radialLowerBound ((hd r).mp (radialSummable hr))
  · rw [← ENNReal.pow_lt_pow_left_iff (n := 2) two_ne_zero, hsq, ← ENNReal.coe_pow] at hr
    exact radialLowerBound ((hd r).mpr (radialSummable hr))

abbrev DoublingExponentsTakesTheSquareRootOfTheRadius := exercise_10_2_12

theorem exercise_10_2_13 (a : ℕ → ℝ) (hpos : 0 < SeriesRadius a)
    (hfin : SeriesRadius a < ⊤) :
    SeriesRadius (SparseCoefficients (fun k => k ^ 2) a) = 1 := by
  have hs := sparseSummable (Nat.pow_left_strictMono (n := 2) two_ne_zero).injective a
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    obtain ⟨s, hs', -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hfin
    have h1 : 1 < (r : ℝ) := NNReal.one_lt_coe.mpr (ENNReal.one_lt_coe_iff.mp hr)
    have hg : ∀ᶠ k : ℕ in atTop, (s : ℝ) ≤ (r : ℝ) ^ k :=
      (tendsto_pow_atTop_atTop_of_one_lt h1).eventually (eventually_ge_atTop (s : ℝ))
    apply hs'.not_ge
    apply radialLowerBound
    refine Summable.of_norm_bounded_eventually_nat ((hs r).mp (radialSummable hr')) ?_
    filter_upwards [hg] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg s.coe_nonneg _)),
      pow_two, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.coe_nonneg hk k) (abs_nonneg _)
  · obtain ⟨s, hs₀, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
    have h0 : 0 < (s : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hs₀)
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    have h1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp hr)
    have hg : ∀ᶠ k : ℕ in atTop, (r : ℝ) ^ k < (s : ℝ) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg h1).eventually (gt_mem_nhds h0)
    apply radialLowerBound
    apply (hs r).mpr
    refine Summable.of_norm_bounded_eventually_nat (radialSummable hs') ?_
    filter_upwards [hg] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg r.coe_nonneg _)),
      pow_two, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg r.coe_nonneg _) hk.le k)
      (abs_nonneg _)

abbrev SquareExponentsGiveUnitRadius := exercise_10_2_13

theorem exercise_10_2_15 (a : ℕ → ℝ) (x₀ : ℝ)
    (h : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 0 < k → |a k * x₀ ^ k| ≤ M) :
    (∀ x : ℝ, |x| < |x₀| → PowerAbsolutely a x) ∧ ENNReal.ofReal |x₀| ≤ SeriesRadius a := by
  obtain ⟨M, -, hM⟩ := h
  have hR : ENNReal.ofReal |x₀| ≤ SeriesRadius a := by
    rw [← Real.norm_eq_abs, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
    apply (ofScalars ℝ a).le_radius_of_eventually_le M
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simpa only [ofScalars_norm, coe_nnnorm, Real.norm_eq_abs, abs_mul, abs_pow] using hM k hk
  refine ⟨fun x hx => Chapter03.powerAbsoluteInside ?_, hR⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x)).mpr hx).trans_le hR

abbrev BoundedTermsGiveAbsoluteInteriorAndRadiusBound := exercise_10_2_15

end Bruckner.ElementaryRealAnalysis.Chapter10
