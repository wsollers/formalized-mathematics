import Bruckner.ElementaryRealAnalysis.Chapter11.Continuity
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Piecewise

/-! §11.7, Exercises 6–11 and Note 269. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology
open scoped Classical

variable {n m : ℕ}

private theorem continuousCoordinate (i : Fin n) : Continuous (fun z : Rn n => z i) :=
  PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i

private theorem ratioBound (x y : ℝ) : |(x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2)| ≤ 1 := by
  by_cases h : x ^ 2 + y ^ 2 = 0
  · simp [h]
  have hp := lt_of_le_of_ne (add_nonneg (sq_nonneg x) (sq_nonneg y)) (Ne.symm h)
  rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
  constructor <;> linarith [sq_nonneg x, sq_nonneg y]

theorem exercise_11_7_6 :
    let f := fun z : Rn 2 => z 0 * z 1 * (((z 0) ^ 2 - (z 1) ^ 2) / ((z 0) ^ 2 + (z 1) ^ 2))
    (¬ ContinuousAt (Function.update f 0 7) 0) ∧
    (∀ c : ℝ, ContinuousAt (Function.update f 0 c) 0 ↔ c = 0) := by
  intro f
  have hp : ContinuousWithinAt (fun z : Rn 2 => z 0 * z 1) {0}ᶜ 0 :=
    ((continuousCoordinate (0 : Fin 2)).mul (continuousCoordinate 1)).continuousWithinAt
  have hlim : Tendsto f (𝓝[≠] (0 : Rn 2)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun z => norm_nonneg _) ?_
      (show Tendsto (fun z : Rn 2 => ‖z 0 * z 1‖) (𝓝[≠] 0) (𝓝 0) by
        simpa using hp.tendsto.norm)
    intro z
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      simpa only [Real.norm_eq_abs] using ratioBound (z 0) (z 1))
  have hiff : ∀ c : ℝ, ContinuousAt (Function.update f 0 c) 0 ↔ c = 0 := by
    intro c
    rw [continuousAt_update_same]
    exact ⟨fun hc => tendsto_nhds_unique hc hlim, fun hc => hc.symm ▸ hlim⟩
  exact ⟨fun h => (by norm_num : (7 : ℝ) ≠ 0) ((hiff 7).mp h), hiff⟩

abbrev UniqueContinuousRepairOfTheValueSeven := exercise_11_7_6

theorem exercise_11_7_7 :
    let f := fun z : Rn 2 => (!₂[z 0 * Real.cos (z 1), z 0 * Real.sin (z 1)] : Rn 2)
    ContinuousAt f 0 ∧ Continuous f := by
  intro f
  have hc : Continuous f := by
    apply continuousOn_univ.mp
    intro z _
    apply (p699_l13 f univ z).mpr
    intro i
    have hr := continuousCoordinate (0 : Fin 2)
    have hθ := continuousCoordinate (1 : Fin 2)
    fin_cases i
    · exact (hr.mul (Real.continuous_cos.comp hθ)).continuousWithinAt
    · exact (hr.mul (Real.continuous_sin.comp hθ)).continuousWithinAt
  exact ⟨hc.continuousAt, hc⟩

abbrev PolarCoordinateMapIsContinuousEverywhere := exercise_11_7_7

theorem exercise_11_7_8 (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun z : Rn n => MvPolynomial.eval (fun i => z i) p) := by
  apply continuousOn_univ.mp
  intro z hz
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuousWithinAt_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval_add]
    exact (exercise_11_7_4 1 hp hq).1
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul (continuousCoordinate i).continuousWithinAt

abbrev RealMultivariatePolynomialsAreContinuous := @exercise_11_7_8

theorem exercise_11_7_9 :
    let B := Metric.closedBall (0 : Rn 3) 1
    let a := (!₂[1, 0, 0] : Rn 3)
    let r := fun z : Rn 3 => 1 - (z 0) ^ 2 - (z 1) ^ 2 - (z 2) ^ 2
    a ∈ B ∧ (∀ z ∈ B, 0 ≤ r z) ∧ ContinuousWithinAt (fun z => Real.sqrt (r z)) B a := by
  intro B a r
  have hB (z : Rn 3) : z ∈ B ↔ (z 0) ^ 2 + ((z 1) ^ 2 + (z 2) ^ 2) ≤ 1 := by
    dsimp only [B]
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_two] <;> rfl
  refine ⟨(hB a).mpr ?_, ?_, ?_⟩
  · change (1 : ℝ) ^ 2 + (0 ^ 2 + 0 ^ 2) ≤ 1
    norm_num
  · intro z hz
    dsimp only [r]
    linarith [(hB z).mp hz]
  · have hc : Continuous r :=
      (((continuous_const.sub ((continuousCoordinate (0 : Fin 3)).pow 2)).sub
        ((continuousCoordinate 1).pow 2)).sub ((continuousCoordinate 2).pow 2))
    exact hc.sqrt.continuousWithinAt

abbrev HemisphereHeightIsContinuousAtTheBallBoundary := exercise_11_7_9

theorem exercise_11_7_10 (m : ℕ) : Continuous (fun z : Rn m => ‖z‖) :=
  continuous_norm

abbrev EuclideanNormIsContinuous := exercise_11_7_10

theorem exercise_11_7_11 {f : Rn n → Rn m} (hf : Continuous f) :
    Continuous (fun z => ‖f z‖) :=
  (exercise_11_7_10 m).comp hf

abbrev NormOfAContinuousEuclideanMap := @exercise_11_7_11

abbrev note_269 := @exercise_11_7_11

abbrev ComposeWithTheContinuousNorm := @note_269

end Bruckner.ElementaryRealAnalysis.Chapter11
