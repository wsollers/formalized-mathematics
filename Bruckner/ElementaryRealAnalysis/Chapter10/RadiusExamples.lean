import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTestsEndpoints
import Bruckner.ElementaryRealAnalysis.Chapter09.Introduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §10.2, Examples 10.2–10.6 and Exercises 10.2.3–10.2.4. A series
beginning at degree one has a zero constant coefficient, even for `k^k`.
The endpoint at minus one in Example 10.4 starts with minus one. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set FormalMultilinearSeries
open Chapter03 (OrderedSum PowerSeriesTerms PowerConverges PowerAbsolutely PowerConditional)
open scoped Topology NNReal ENNReal

namespace RadiusExamples

abbrev Diagonal (k : ℕ) : ℝ := if k = 0 then 0 else (k : ℝ) ^ k

abbrev InversePower (p k : ℕ) : ℝ := if k = 0 then 0 else 1 / (k : ℝ) ^ p

abbrev InverseDiagonal (k : ℕ) : ℝ := if k = 0 then 0 else 1 / (k : ℝ) ^ k

abbrev BackwardRatioLimitOne (a : ℕ → ℝ) : Prop :=
  Tendsto (fun k => |a k / a (k + 1)|) atTop (𝓝 1)

private theorem inversePowerTerm (p : ℕ) (x : ℝ) {k : ℕ} (hk : 0 < k) :
    PowerSeriesTerms (InversePower p) x k = x ^ k / (k : ℝ) ^ p := by
  simp only [PowerSeriesTerms, Chapter03.p193_l22, InversePower, if_neg hk.ne',
    div_eq_mul_inv, one_mul, mul_one, mul_comm]

private theorem inverseDiagonalTerm (x : ℝ) {k : ℕ} (hk : 0 < k) :
    PowerSeriesTerms InverseDiagonal x k = x ^ k / (k : ℝ) ^ k :=
  inversePowerTerm k x hk

private theorem zeroCentered (a : ℕ → ℝ) (x : ℝ) :
    x ∈ ConvergenceSet a 0 ↔ PowerConverges a x := by
  change PowerConverges a (x - 0) ↔ _
  rw [sub_zero]

end RadiusExamples

open RadiusExamples

theorem example_10_2_terms (x : ℝ) :
    (∑ k ∈ Finset.range 4, PowerSeriesTerms Diagonal x k) = x + 4 * x ^ 2 + 27 * x ^ 3 ∧
    (∀ k : ℕ, 0 < k → PowerSeriesTerms Diagonal x k = ((k : ℝ) * x) ^ k) ∧
    (Tendsto (PowerSeriesTerms Diagonal x) atTop (𝓝 0) ↔ x = 0) := by
  have he (k : ℕ) (hk : 0 < k) : PowerSeriesTerms Diagonal x k = ((k : ℝ) * x) ^ k := by
    simp only [PowerSeriesTerms, Chapter03.p193_l22, Diagonal, if_neg hk.ne', mul_pow]
  refine ⟨?_, he, ?_⟩
  · norm_num [Finset.sum_range_succ, PowerSeriesTerms, Chapter03.p193_l22, Diagonal] <;> ring
  constructor
  · intro ht
    by_contra hx
    have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (abs_pos.mpr hx)
    have hs := ht.abs.eventually_lt_const (show |(0 : ℝ)| < 1 by simp)
    obtain ⟨k, hk, hgk, hsk⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((hg.eventually (eventually_ge_atTop 1)).and hs)).exists
    rw [he k hk, abs_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hsk
    exact (one_le_pow₀ hgk).not_gt hsk
  · rintro rfl
    exact Chapter03.p149_l27 (Chapter03.exercise_3_6_25_c Diagonal).1

abbrev DiagonalExpansionAndZeroTermTest := example_10_2_terms

theorem example_10_2 : ConvergenceSet Diagonal 0 = {0} := by
  ext x
  rw [zeroCentered, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact (example_10_2_terms x).2.2.mp (Chapter03.p149_l27 hs)
  · rintro rfl
    exact ⟨_, (Chapter03.exercise_3_6_25_c Diagonal).1⟩

abbrev DiagonalSeriesOnlyAtZero := example_10_2

theorem example_10_3 : ConvergenceSet (fun _ => 1) 0 = Ioo (-1) 1 := by
  ext x
  have he : PowerSeriesTerms (fun _ => 1) x = fun k => x ^ k := by
    funext k
    simp only [PowerSeriesTerms, Chapter03.p193_l22, one_mul]
  rw [zeroCentered, mem_Ioo, ← abs_lt]
  unfold PowerConverges
  rw [he]
  constructor
  · rintro ⟨s, hs⟩
    exact tendsto_pow_atTop_nhds_zero_iff.mp (Chapter03.p149_l27 hs)
  · intro hx
    exact ⟨_, (summable_geometric_of_abs_lt_one hx).hasSum.tendsto_sum_nat⟩

abbrev GeometricSeriesOpenUnitInterval := example_10_3

private theorem inversePowerRoot (x : ℝ) (p : ℕ) :
    Tendsto (fun k : ℕ => (|x| ^ k / (k : ℝ) ^ p) ^ (1 / (k : ℝ))) atTop (𝓝 |x|) := by
  have ht := (tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow p
  rw [one_pow] at ht
  have h := (tendsto_const_nhds (x := |x|)).div ht one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [Pi.div_apply, Function.comp_apply, one_div]
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) hk.ne',
    ← Real.rpow_natCast_mul (Nat.cast_nonneg k), mul_comm (p : ℝ),
    Real.rpow_mul_natCast (Nat.cast_nonneg k)]

theorem example_10_4_root (x : ℝ) :
    Tendsto (fun k : ℕ => (|x| ^ k / (k : ℝ)) ^ (1 / (k : ℝ))) atTop (𝓝 |x|) ∧
    limsup (fun k : ℕ => (|x| ^ k / (k : ℝ)) ^ (1 / (k : ℝ))) atTop = |x| := by
  have h := inversePowerRoot x 1
  simp only [pow_one] at h
  exact ⟨h, h.limsup_eq⟩

abbrev HarmonicPowerRootLimitAndLimsup := example_10_4_root

theorem harmonicPowerTail (x s : ℝ) :
    OrderedSum (PowerSeriesTerms (InversePower 1) x) s ↔
      OrderedSum (fun k : ℕ => x ^ (k + 1) / ((k : ℝ) + 1)) s := by
  rw [Chapter03.p145_l26 _ 1, Finset.sum_range_one]
  have h0 : PowerSeriesTerms (InversePower 1) x 0 = 0 := by
    simp [PowerSeriesTerms, Chapter03.p193_l22, InversePower]
  have hs (k : ℕ) : PowerSeriesTerms (InversePower 1) x (1 + k) =
      x ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [Nat.add_comm 1, inversePowerTerm 1 x (Nat.succ_pos k), Nat.cast_succ, pow_one]
  simp only [h0, sub_zero, hs]

theorem example_10_4_endpoints :
    OrderedSum (PowerSeriesTerms (InversePower 1) (-1)) (-Real.log 2) ∧
    PowerConditional (InversePower 1) (-1) ∧ ¬ PowerConverges (InversePower 1) 1 := by
  have hl : OrderedSum (PowerSeriesTerms (InversePower 1) (-1)) (-Real.log 2) := by
    rw [harmonicPowerTail]
    simpa only [pow_succ, mul_neg_one, neg_div, neg_one_mul] using
      Chapter03.theorem_3_9 Chapter09.p560_l43.2 (-1)
  have hr : ¬ PowerConverges (InversePower 1) 1 := by
    rintro ⟨s, hs⟩
    have hh := (harmonicPowerTail 1 s).mp hs
    simp only [one_pow] at hh
    exact not_tendsto_atTop_of_tendsto_nhds hh Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine ⟨hl, ⟨⟨_, hl⟩, fun ha => hr ?_⟩, hr⟩
  exact Chapter03.PowerAbsolutely.converges (Chapter03.exercise_3_6_25_a ha (by simp))

abbrev HarmonicPowerNegativeLogTwoAndDivergentRightEndpoint := example_10_4_endpoints

private theorem unitRadiusFromRatio {a : ℕ → ℝ}
    (h : Tendsto (fun k => |a k / a (k + 1)|) atTop (𝓝 1)) : SeriesRadius a = 1 := by
  rw [← ENNReal.coe_one]
  apply ofScalars_radius_eq_of_tendsto ℝ a (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simpa only [abs_div, Real.norm_eq_abs, NNReal.coe_one] using h

private theorem inversePowerRatio (p : ℕ) :
    Tendsto (fun k => |InversePower p k / InversePower p (k + 1)|) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    tendsto_one_div_atTop_nhds_zero_nat).pow p
  rw [add_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn : k + 1 ≠ 0 := (Nat.succ_pos k).ne'
  simp only [InversePower, if_neg hk.ne', if_neg hn, Nat.cast_add, Nat.cast_one]
  rw [abs_of_pos (by positivity),
    show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / k by field_simp <;> ring, div_pow]
  field_simp <;> ring

theorem exercise_10_2_3 :
    (SeriesRadius (fun _ => 1) = 1 ∧ BackwardRatioLimitOne (fun _ => 1)) ∧
    (SeriesRadius (InversePower 1) = 1 ∧ BackwardRatioLimitOne (InversePower 1)) ∧
    (SeriesRadius (InversePower 2) = 1 ∧ BackwardRatioLimitOne (InversePower 2)) := by
  refine ⟨⟨Chapter03.exercise_3_6_25_d.2.2.1, ?_⟩,
    ⟨unitRadiusFromRatio (inversePowerRatio 1), inversePowerRatio 1⟩,
    ⟨unitRadiusFromRatio (inversePowerRatio 2), inversePowerRatio 2⟩⟩
  simpa only [BackwardRatioLimitOne, div_one, abs_one] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

abbrev ThreeUnitRadiiAndBackwardRatioLimits := exercise_10_2_3

private theorem windowAtRadius {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : SeriesRadius a = ENNReal.ofReal r) (x : ℝ) :
    x ∈ ConvergenceSet a 0 ↔
      (-r < x ∨ -r = x ∧ PowerConverges a (-r)) ∧
      (x < r ∨ x = r ∧ PowerConverges a r) := by
  rw [zeroCentered]
  constructor
  · intro hx
    have hb := (ENNReal.ofReal_le_ofReal_iff hr.le).mp
      ((Chapter03.PowerConverges.le_radius hx).trans_eq h)
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    constructor
    · rcases hl.lt_or_eq with hl | e
      · exact Or.inl hl
      · exact Or.inr ⟨e, e.symm ▸ hx⟩
    · rcases hu.lt_or_eq with hu | e
      · exact Or.inl hu
      · exact Or.inr ⟨e, e ▸ hx⟩
  · rintro ⟨hl, hu⟩
    rcases hl with hl | ⟨e, hc⟩
    · rcases hu with hu | ⟨e, hc⟩
      · apply Chapter03.PowerAbsolutely.converges
        exact Chapter03.powerAbsoluteInside
          (((ENNReal.ofReal_lt_ofReal_iff hr).mpr (abs_lt.mpr ⟨hl, hu⟩)).trans_eq h.symm)
      · exact e.symm ▸ hc
    · exact e ▸ hc

theorem example_10_4 :
    ConvergenceSet (InversePower 1) 0 = Ico (-1) 1 ∧
    ∀ x : ℝ, |x| < 1 → PowerAbsolutely (InversePower 1) x := by
  have hr := exercise_10_2_3.2.1.1
  constructor
  · have hu : SeriesRadius (InversePower 1) = ENNReal.ofReal 1 := hr.trans ENNReal.ofReal_one.symm
    ext x
    rw [windowAtRadius zero_lt_one hu]
    simp only [example_10_4_endpoints.2.1.1, example_10_4_endpoints.2.2,
      and_true, and_false, or_false, ← le_iff_lt_or_eq, mem_Ico]
  · intro x hx
    exact Chapter03.powerAbsoluteInside ((ENNReal.ofReal_lt_one.mpr hx).trans_eq hr.symm)

abbrev HarmonicPowerLeftClosedUnitInterval := example_10_4

/-- The comparison series printed with lower index zero would require a
real reciprocal of the square of zero. -/
theorem p618_l27_counterexample : ¬ ∃ y : ℝ, (0 : ℝ) ^ 2 * y = 1 := by
  simp

abbrev ZeroSquareHasNoMultiplicativeInverse := p618_l27_counterexample

theorem p618_l27_corrected : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))

abbrev ReciprocalSquaresStartingAtOne := p618_l27_corrected

theorem example_10_5_comparison (x : ℝ) (hx : |x| ≤ 1) :
    (∀ k : ℕ, 0 < k → |x ^ k / (k : ℝ) ^ 2| ≤ 1 / (k : ℝ) ^ 2) ∧
    PowerAbsolutely (InversePower 2) x := by
  have hb (k : ℕ) (_ : 0 < k) : |x ^ k / (k : ℝ) ^ 2| ≤ 1 / (k : ℝ) ^ 2 := by
    rw [abs_div, abs_pow, abs_of_nonneg (sq_nonneg (k : ℝ))]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx) (sq_nonneg _)
  refine ⟨hb, ?_⟩
  unfold PowerAbsolutely
  apply (summable_nat_add_iff (f := fun k => |PowerSeriesTerms (InversePower 2) x k|) 1).mp
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) p618_l27_corrected
  rw [inversePowerTerm _ _ (Nat.succ_pos n)]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hb (n + 1) (Nat.succ_pos n)

abbrev ReciprocalSquarePowerSeriesAbsoluteComparison := example_10_5_comparison

theorem example_10_5_growth (x : ℝ) (hx : 1 < |x|) :
    Tendsto (fun k => |PowerSeriesTerms (InversePower 2) x k|) atTop atTop := by
  have hp : 0 < |x| := zero_lt_one.trans hx
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / |x| ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_const_div_const_pow_of_one_lt 2 hx, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact div_pos (pow_pos (Nat.cast_pos.mpr hk) _) (pow_pos hp _)
  refine ht.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  change ((k : ℝ) ^ 2 / |x| ^ k)⁻¹ = _
  rw [inv_div, inversePowerTerm _ _ hk, abs_div, abs_pow, abs_of_nonneg (sq_nonneg (k : ℝ))]

abbrev ReciprocalSquarePowerTermsGrowOutsideUnitInterval := example_10_5_growth

theorem example_10_5 :
    ConvergenceSet (InversePower 2) 0 = Icc (-1) 1 ∧
    (∀ x : ℝ, PowerAbsolutely (InversePower 2) x ↔ |x| ≤ 1) ∧
    ∀ x : ℝ, Tendsto (fun k : ℕ => (|x| ^ k / (k : ℝ) ^ 2) ^ (1 / (k : ℝ)))
      atTop (𝓝 |x|) := by
  have bound (x : ℝ) (h : PowerConverges (InversePower 2) x) : |x| ≤ 1 := by
    obtain ⟨s, hs⟩ := h
    exact le_of_not_gt fun hx => not_tendsto_atTop_of_tendsto_nhds (Chapter03.p149_l27 hs).abs
      (example_10_5_growth x hx)
  refine ⟨?_, fun x => ⟨fun ha => bound x ha.converges, fun hx =>
    (example_10_5_comparison x hx).2⟩, fun x => inversePowerRoot x 2⟩
  ext x
  rw [zeroCentered, mem_Icc, ← abs_le]
  exact ⟨bound x, fun hx => (example_10_5_comparison x hx).2.converges⟩

abbrev ReciprocalSquarePowerClosedUnitInterval := example_10_5

theorem example_10_6_root (x : ℝ) :
    (∀ k : ℕ, 0 < k → (|x| ^ k / (k : ℝ) ^ k) ^ (1 / (k : ℝ)) = |x| * (1 / (k : ℝ))) ∧
    Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => (|x| ^ k / (k : ℝ) ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 0) := by
  have he (k : ℕ) (hk : 0 < k) :
      (|x| ^ k / (k : ℝ) ^ k) ^ (1 / (k : ℝ)) = |x| * (1 / (k : ℝ)) := by
    rw [← div_pow, one_div, Real.pow_rpow_inv_natCast (by positivity) hk.ne', div_eq_mul_inv]
  have ht := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨he, ht, ?_⟩
  have h := ht.const_mul |x|
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact (he k hk).symm

abbrev ReciprocalDiagonalRootLimit := example_10_6_root

theorem example_10_6_ratio (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun k => |PowerSeriesTerms InverseDiagonal x (k + 1) /
      PowerSeriesTerms InverseDiagonal x k|) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity) ?_
    intro k
    dsimp only
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) k) (by positivity)
  have h := ht.const_mul |x|
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hp := abs_pos.mpr hx
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [inverseDiagonalTerm _ (Nat.succ_pos k), inverseDiagonalTerm _ hk, Nat.cast_succ,
    pow_succ x, abs_div, abs_div, abs_div, abs_mul, abs_pow x,
    abs_of_pos (pow_pos (show 0 < (k : ℝ) + 1 by positivity) (k + 1)),
    abs_of_pos (pow_pos hk' k)]
  field_simp <;> ring

abbrev ReciprocalDiagonalForwardRatioLimit := example_10_6_ratio

theorem p618_l59_counterexample :
    (1 : ℝ) = 2 * |(1 / 2 : ℝ)| ∧
    ¬ |(1 / 2 : ℝ) / 1| ^ (1 : ℕ) < 1 / 2 ^ (1 : ℕ) := by
  norm_num

abbrev StrictGeometricComparisonFailsAtEquality := p618_l59_counterexample

theorem p618_l59_corrected (x : ℝ) (k : ℕ) (hk : 0 < k) :
    (2 * |x| ≤ (k : ℝ) → |x / (k : ℝ)| ^ k ≤ 1 / 2 ^ k) ∧
    (2 * |x| < (k : ℝ) → |x / (k : ℝ)| ^ k < 1 / 2 ^ k) := by
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [abs_div, abs_of_pos hp, show (1 : ℝ) / 2 ^ k = (1 / 2 : ℝ) ^ k by rw [div_pow, one_pow]]
  constructor
  · intro h
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hp (by norm_num)]
    linarith
  · intro h
    refine pow_lt_pow_left₀ ?_ (by positivity) hk.ne'
    rw [div_lt_div_iff₀ hp (by norm_num)]
    linarith

abbrev ReciprocalDiagonalWeakAndStrictBounds := p618_l59_corrected

theorem example_10_6 :
    ConvergenceSet InverseDiagonal 0 = univ ∧ ∀ x, PowerAbsolutely InverseDiagonal x := by
  have ha (x : ℝ) : PowerAbsolutely InverseDiagonal x := by
    have hs : Summable (PowerSeriesTerms InverseDiagonal x) := by
      apply Summable.of_norm_bounded_eventually_nat
        (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 * |x|))]
        with k hk hx
      rw [Real.norm_eq_abs, inverseDiagonalTerm _ hk, ← div_pow, abs_pow, div_pow, one_pow]
      exact (p618_l59_corrected x k hk).1 hx
    exact hs.abs
  exact ⟨eq_univ_of_forall fun x => (zeroCentered _ _).mpr (ha x).converges, ha⟩

abbrev ReciprocalDiagonalEntireByComparison := example_10_6

private theorem rootAsReal (a : ℝ) (k : ℕ) :
    ((‖a‖₊ ^ (1 / (k : ℝ)) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (|a| ^ (1 / (k : ℝ))) := by
  rw [← Real.norm_eq_abs, ← coe_nnnorm, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]

theorem exercise_10_2_4 : SeriesRadius Diagonal = 0 ∧ SeriesRadius InverseDiagonal = ⊤ := by
  constructor
  · rw [← ENNReal.inv_top]
    apply Chapter03.exercise_3_6_25_f Diagonal
    refine (ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    change ENNReal.ofReal (k : ℝ) = _
    rw [rootAsReal, Diagonal, if_neg hk.ne',
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) _), one_div,
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) hk.ne']
  · rw [← ENNReal.inv_zero]
    apply Chapter03.exercise_3_6_25_f InverseDiagonal
    have ht := ENNReal.tendsto_ofReal (example_10_6_root 1).2.2
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    rw [rootAsReal, InverseDiagonal, if_neg hk.ne', abs_one, one_pow, abs_of_pos (by positivity)]

abbrev DiagonalAndReciprocalDiagonalExtremeRadii := exercise_10_2_4

theorem p621_l17 (r : ℝ) (hr : 0 < r) :
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ ConvergenceSet a 0 = Ioo (-r) r) ∧
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ ConvergenceSet a 0 = Icc (-r) r) ∧
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ ConvergenceSet a 0 = Ioc (-r) r) ∧
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ ConvergenceSet a 0 = Ico (-r) r) := by
  obtain ⟨⟨b, hb, bl, bu⟩, ⟨c, hc, cl, cu⟩, ⟨d, hd, dl, du⟩, _, ⟨a, ha, al, au⟩⟩ :=
    Chapter03.exercise_3_6_25_h r hr
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩, ⟨c, hc, ?_⟩, ⟨d, hd, ?_⟩⟩
  · ext x
    simp only [windowAtRadius hr ha, al, au, and_false, or_false, mem_Ioo]
  · ext x
    simp only [windowAtRadius hr hb, bl.converges, bu.converges, and_true,
      ← le_iff_lt_or_eq, mem_Icc]
  · ext x
    simp only [windowAtRadius hr hc, cl, cu.1, and_false, or_false, and_true,
      ← le_iff_lt_or_eq, mem_Ioc]
  · ext x
    simp only [windowAtRadius hr hd, dl.1, du, and_false, or_false, and_true,
      ← le_iff_lt_or_eq, mem_Ico]

abbrev FourConvergenceIntervalsAtEveryPositiveFiniteRadius := p621_l17

theorem p621_l21 (r : ℝ) (hr : 0 < r) :
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ PowerConditional a (-r) ∧ ¬ PowerConverges a r) ∧
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ ¬ PowerConverges a (-r) ∧ PowerConditional a r) := by
  have h := Chapter03.exercise_3_6_25_h r hr
  exact ⟨h.2.2.1, h.2.1⟩

abbrev EitherEndpointCanAloneConvergeConditionally := p621_l21

end Bruckner.ElementaryRealAnalysis.Chapter10
