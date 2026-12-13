import Bruckner.ElementaryRealAnalysis.Chapter13.Peano
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Exercise 13.12.59 and Note 373. The real rational power with odd
denominator is the square of the real cube root, hence `|y| ^ (2/3)`,
not Mathlib's real part of the complex power on negative inputs. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Set
open scoped NNReal

def p928_l06 (_x y : ℝ) := 3 * |y| ^ (2 / 3 : ℝ)

abbrev PeanoExampleField := p928_l06

private theorem peanoCube (x : ℝ) : PeanoExampleField 0 (x ^ 3) = 3 * x ^ 2 := by
  unfold PeanoExampleField p928_l06
  rw [abs_pow, ← Real.rpow_natCast_mul (abs_nonneg x) 3,
    show (3 : ℕ) * (2 / 3 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two, sq_abs]

private theorem peanoZero : PeanoExampleField 0 0 = 0 := by
  simpa using peanoCube 0

theorem note_373 {D : Set (Rn 2)} (ho : IsOpen D) (h₀ : !₂[(0 : ℝ), 0] ∈ D)
    (M : ℝ≥0) : ¬ LipschitzInY D PeanoExampleField M := by
  intro h
  have hc : Continuous (fun t : ℝ => (!₂[(0 : ℝ), t ^ 3] : Rn 2)) :=
    Picard.coordinates.comp (continuous_const.prodMk (continuous_id'.pow 3))
  have hz : (0 : ℝ) ∈ (fun t : ℝ => (!₂[(0 : ℝ), t ^ 3] : Rn 2)) ⁻¹' D := by
    simpa only [mem_preimage, zero_pow (by decide : (3 : ℕ) ≠ 0)] using h₀
  obtain ⟨δ, hδ, hu⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0 hz
  have hM : 0 < (M : ℝ) + 1 := by positivity
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ (one_div_pos.mpr hM))
  obtain ⟨hd, hm⟩ := lt_min_iff.mp ht'
  have hball : t ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  have hD : !₂[(0 : ℝ), t ^ 3] ∈ D := hu hball
  have hle := p901_l06.mp h 0 (t ^ 3) 0 hD h₀
  rw [peanoCube, peanoZero, sub_zero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 3 * t ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ t ^ 3)] at hle
  have hlt : (M : ℝ) * t < 3 := by nlinarith [(lt_div_iff₀ hM).mp hm]
  nlinarith [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos ht)]

abbrev PeanoFieldFailsEveryLocalVerticalLipschitzBound := @note_373

theorem exercise_13_12_59 :
    Continuous (fun z : Rn 2 => PeanoExampleField (z 0) (z 1)) ∧
    (∀ d : ℝ, 0 < d →
      PeanoInitialValueProblem univ PeanoExampleField 0 0 (Icc (-d) d) (fun _ => 0) ∧
      PeanoInitialValueProblem univ PeanoExampleField 0 0 (Icc (-d) d) (fun t => t ^ 3) ∧
      ¬ EqOn (fun _ : ℝ => (0 : ℝ)) (fun t => t ^ 3) (Icc (-d) d)) ∧
    (∀ M : ℝ≥0, ¬ LipschitzInY univ PeanoExampleField M) := by
  refine ⟨?_, ?_, note_373 isOpen_univ (mem_univ _)⟩
  · have hc : Continuous (fun z : Rn 2 => z 1) := PiLp.continuous_apply 2 _ _
    exact continuous_const.mul (hc.abs.rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3)))
  · intro d hd
    have hz : (0 : ℝ) ∈ Icc (-d) d := ⟨neg_nonpos.mpr hd.le, hd.le⟩
    refine ⟨⟨hz, rfl, fun _ _ => mem_univ _, ?_⟩,
      ⟨hz, by norm_num, fun _ _ => mem_univ _, ?_⟩, ?_⟩
    · intro t _
      change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (PeanoExampleField 0 0) _ t
      rw [peanoZero]
      exact (hasDerivAt_const _ _).hasDerivWithinAt
    · intro t _
      change HasDerivWithinAt (fun x : ℝ => x ^ 3) (PeanoExampleField 0 (t ^ 3)) _ t
      rw [peanoCube]
      exact (show HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t by
        simpa using (hasDerivAt_id' t).fun_pow 3).hasDerivWithinAt
    · intro he
      exact (pow_ne_zero 3 hd.ne') (he (right_mem_Icc.mpr (by linarith : -d ≤ d))).symm

abbrev PeanoZeroAndCubicSolutionsDoNotContradictPicard := exercise_13_12_59

end Bruckner.ElementaryRealAnalysis.Chapter13
