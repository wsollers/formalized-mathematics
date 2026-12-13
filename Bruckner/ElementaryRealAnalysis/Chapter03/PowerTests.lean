import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! §3.6, Exercise 25. The radius takes values in the extended nonnegative reals.
Only the absolute test uses unordered summability; the defining set uses prefixes. -/

noncomputable section

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset FormalMultilinearSeries
open scoped Topology NNReal ENNReal

abbrev p193_l22 (a : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ := a k * x ^ k

abbrev PowerSeriesTerms := p193_l22

abbrev PowerConverges (a : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ s, OrderedSum (PowerSeriesTerms a x) s

abbrev PowerAbsolutely (a : ℕ → ℝ) (x : ℝ) : Prop :=
  Summable fun n => |PowerSeriesTerms a x n|

theorem powerAbsoluteIffOrdered (a : ℕ → ℝ) (x : ℝ) :
    PowerAbsolutely a x ↔ ∃ s, OrderedSum (fun n => |PowerSeriesTerms a x n|) s := by
  unfold PowerAbsolutely Summable
  exact exists_congr fun s => hasSum_iff_tendsto_nat_of_nonneg (fun _ => abs_nonneg _) s

theorem PowerAbsolutely.converges {a : ℕ → ℝ} {x : ℝ} (h : PowerAbsolutely a x) :
    PowerConverges a x := by
  exact ⟨_, (Summable.of_abs h).hasSum.tendsto_sum_nat⟩

theorem exercise_3_6_25_a {a : ℕ → ℝ} {x x₀ : ℝ} (h : PowerAbsolutely a x₀)
    (hx : |x| ≤ |x₀|) : PowerAbsolutely a x := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) h
  simp only [PowerSeriesTerms, p193_l22, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx n) (abs_nonneg _)

abbrev PowerAbsoluteOnSmallerClosedInterval := @exercise_3_6_25_a

theorem exercise_3_6_25_b {a : ℕ → ℝ} {x x₀ : ℝ} (h : PowerConverges a x₀)
    (hx : |x| < |x₀|) : PowerAbsolutely a x := by
  obtain ⟨s, hs⟩ := h
  exact (summable_powerSeries_of_norm_lt (f := a) (w := x₀) (z := x)
    (Tendsto.cauchySeq hs) (by simpa only [Real.norm_eq_abs] using hx)).abs

abbrev PowerAbsoluteOnSmallerOpenInterval := @exercise_3_6_25_b

abbrev p193_l32 (a : ℕ → ℝ) : ℝ≥0∞ := (ofScalars ℝ a).radius

abbrev PowerRadius := p193_l32

private theorem powerPointBound {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {a : ℕ → 𝕂} {x s : 𝕂}
    (h : Tendsto (fun n => ∑ k ∈ range n, a k * x ^ k) atTop (𝓝 s)) :
    (‖x‖₊ : ℝ≥0∞) ≤ (ofScalars 𝕂 a).radius := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq (f := fun k => a k * x ^ k) h.cauchySeq
  apply (ofScalars 𝕂 a).le_radius_of_bound C
  intro n
  rw [ofScalars_norm, coe_nnnorm]
  simpa only [norm_mul, norm_pow] using hC n

private theorem powerInterior {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {a : ℕ → 𝕂} {x : 𝕂} (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕂 a).radius) :
    Summable fun n => ‖a n * x ^ n‖ := by
  simpa only [ofScalars_norm, coe_nnnorm, norm_mul, norm_pow] using
    (ofScalars 𝕂 a).summable_norm_mul_pow hx

theorem PowerConverges.le_radius {a : ℕ → ℝ} {x : ℝ} (h : PowerConverges a x) :
    ENNReal.ofReal |x| ≤ PowerRadius a := by
  obtain ⟨s, hs⟩ := h
  rw [← Real.norm_eq_abs, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  exact powerPointBound (a := a) (x := x) hs

theorem powerAbsoluteInside {a : ℕ → ℝ} {x : ℝ}
    (hx : ENNReal.ofReal |x| < PowerRadius a) : PowerAbsolutely a x := by
  rw [← Real.norm_eq_abs, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal] at hx
  simpa only [Real.norm_eq_abs] using powerInterior (a := a) (x := x) hx

/-- The point zero always contributes the constant term. Clipping negative points
at zero in the extended supremum therefore does not change the upper cut. -/
theorem exercise_3_6_25_c (a : ℕ → ℝ) :
    OrderedSum (PowerSeriesTerms a 0) (a 0) ∧
    PowerRadius a = sSup (ENNReal.ofReal '' {t : ℝ | PowerConverges a t}) ∧
    (∀ x : ℝ, ENNReal.ofReal |x| < PowerRadius a → PowerAbsolutely a x) ∧
    (∀ x : ℝ, PowerRadius a < ENNReal.ofReal |x| → ¬ PowerConverges a x) := by
  refine ⟨?_, le_antisymm ?_ ?_, fun _ => powerAbsoluteInside,
    fun _ hx h => hx.not_ge h.le_radius⟩
  · have h : HasSum (PowerSeriesTerms a 0) (∑ k ∈ range 1, PowerSeriesTerms a 0 k) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      have hk' : k ≠ 0 := by simpa using hk
      simp [PowerSeriesTerms, p193_l22, zero_pow hk']
    simpa [PowerSeriesTerms, p193_l22] using h.tendsto_sum_nat
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    have h : PowerAbsolutely a (r : ℝ) := by
      apply powerAbsoluteInside
      simpa only [abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hr
    exact le_sSup ⟨(r : ℝ), h.converges, ENNReal.ofReal_coe_nnreal⟩
  · apply sSup_le
    rintro _ ⟨t, ht, rfl⟩
    exact (ENNReal.ofReal_le_ofReal (le_abs_self t)).trans
      (PowerConverges.le_radius (a := a) ht)

abbrev PowerRadiusFromOrderedConvergence := exercise_3_6_25_c

abbrev ComplexPowerConverges (a : ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ s, Tendsto (fun n => ∑ k ∈ range n, a k * z ^ k) atTop (𝓝 s)

/-- The disk description has to leave the boundary circle undecided. -/
theorem p193_l45_corrected (a : ℕ → ℂ) (z : ℂ) :
    ((‖z‖₊ : ℝ≥0∞) < (ofScalars ℂ a).radius →
      (Summable fun n => ‖a n * z ^ n‖) ∧ ComplexPowerConverges a z) ∧
    ((ofScalars ℂ a).radius < (‖z‖₊ : ℝ≥0∞) → ¬ ComplexPowerConverges a z) := by
  constructor
  · intro hz
    have h := powerInterior (a := a) (x := z) hz
    exact ⟨h, _, h.of_norm.hasSum.tendsto_sum_nat⟩
  · rintro hz ⟨s, hs⟩
    exact hz.not_ge (powerPointBound (a := a) (x := z) hs)

abbrev ComplexPowerDiskOffBoundary := p193_l45_corrected

theorem exercise_3_6_25_e (a : ℕ → ℝ) {L : ℝ≥0∞}
    (h : Tendsto (fun n => ENNReal.ofReal |a (n + 1)| / ENNReal.ofReal |a n|)
      atTop (𝓝 L)) : PowerRadius a = L⁻¹ := by
  apply ofScalars_radius_eq_inv_of_tendsto_ENNReal ℝ a
  simpa only [Real.norm_eq_abs] using h

abbrev PowerRadiusByRatio := @exercise_3_6_25_e

theorem exercise_3_6_25_g (a : ℕ → ℝ) :
    PowerRadius a =
      (limsup (fun n => ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop)⁻¹ := by
  have hn (n : ℕ) : ‖ofScalars ℝ a n‖₊ = ‖a n‖₊ := by
    apply NNReal.eq
    exact ofScalars_norm ℝ a n
  have h := (ofScalars ℝ a).radius_inv_eq_limsup
  simp only [hn] at h
  rw [← h, inv_inv]

abbrev PowerRadiusCauchyHadamard := exercise_3_6_25_g

theorem exercise_3_6_25_f (a : ℕ → ℝ) {L : ℝ≥0∞}
    (h : Tendsto (fun n => ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 L)) :
    PowerRadius a = L⁻¹ := by
  rw [exercise_3_6_25_g, h.limsup_eq]

abbrev PowerRadiusByRoot := @exercise_3_6_25_f

theorem geometricPowerRadius (R : ℝ) (hR : 0 < R) :
    PowerRadius (fun n => 1 / R ^ n) = ENNReal.ofReal R := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  change PowerRadius _ = ENNReal.ofReal (r : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  apply ofScalars_radius_eq_of_tendsto ℝ (fun n => 1 / R ^ n) (ne_of_gt (show 0 < r from hR))
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  change R = ‖1 / R ^ n‖ / ‖1 / R ^ (n + 1)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (pow_pos hR n)),
    abs_of_pos (one_div_pos.mpr (pow_pos hR (n + 1))), pow_succ]
  field_simp

theorem exercise_3_6_25_d :
    PowerRadius (fun n => (n.factorial : ℝ)) = 0 ∧
    PowerRadius (fun n => 1 / (n.factorial : ℝ)) = ⊤ ∧
    PowerRadius (fun _ => 1) = 1 ∧
    PowerRadius (fun n => 1 / (2 : ℝ) ^ n) = 2 ∧
    PowerRadius (fun n => 1 / (Real.sqrt 2) ^ n) = ENNReal.ofReal (Real.sqrt 2) := by
  have hf (n : ℕ) : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine ⟨?_, ?_, ?_, ?_, geometricPowerRadius _ (by positivity)⟩
  · apply ofScalars_radius_eq_zero_of_tendsto ℝ (fun n => (n.factorial : ℝ))
    have h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hf _), abs_of_pos (hf _),
      Nat.factorial_succ, Nat.cast_mul]
    exact (mul_div_cancel_right₀ _ (hf n).ne').symm
  · apply ofScalars_radius_eq_top_of_tendsto ℝ (fun n => 1 / (n.factorial : ℝ))
    · exact Eventually.of_forall fun n => one_div_ne_zero (hf n).ne'
    · refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr'
        (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (hf _)),
        abs_of_pos (one_div_pos.mpr (hf _)), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp [(hf n).ne']
  · simpa using geometricPowerRadius 1 zero_lt_one
  · simpa using geometricPowerRadius 2 (by positivity)

abbrev FivePowerRadiusExamples := exercise_3_6_25_d

end Bruckner.ElementaryRealAnalysis.Chapter03
