import Bruckner.ElementaryRealAnalysis.Chapter12.EquivalentRemainders
import Bruckner.ElementaryRealAnalysis.Chapter12.TangentLines
import Bruckner.ElementaryRealAnalysis.Chapter12.GradientExamples
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! §12.4.2. The tangent plane to the ellipsoid and the two coordinate
folds of the square-root graph. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Real Filter
open scoped Topology

theorem p710_l11 {f : Rn 2 → ℝ} {z : Rn 2} (hf : DifferentiableAt ℝ f z) :
    Tendsto (fun y => |f y - (f z + (Partial f 0 z * (y 0 - z 0) +
      Partial f 1 z * (y 1 - z 1)))| / ‖y - z‖) (𝓝 z) (𝓝 0) := by
  have h := p732_l14.mp hf.hasFDerivAt
  simp only [p736_l13 hf, Fin.sum_univ_two, PiLp.sub_apply] at h
  exact h

abbrev DifferentiableSurfacesAdmitTangentPlanes := @p710_l11

theorem example_12_14 {z : Rn 2} (hz : 4 * z 0 ^ 2 + z 1 ^ 2 < 36) :
    PlanarDifferentiability EllipsoidHeight z := by
  have h : DifferentiableAt ℝ (fun y : Rn 2 => 36 - 4 * y 0 ^ 2 - y 1 ^ 2) z := by
    have hd (i : Fin 2) : DifferentiableAt ℝ (fun y : Rn 2 => y i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    exact (differentiableAt_const 36 |>.sub
      ((differentiableAt_const 4).mul ((hd 0).pow 2))).sub ((hd 1).pow 2)
  apply definition_12_16_iff.mpr
  unfold EllipsoidHeight p711_l14
  simp only [div_eq_mul_inv]
  exact (h.sqrt (ne_of_gt (by dsimp; linarith))).mul_const _

abbrev UpperEllipsoidIsDifferentiableInTheInterior := @example_12_14

theorem figure_12_3 :
    let z : Rn 2 := !₂[1, 3]
    Tendsto (fun y : Rn 2 => |EllipsoidHeight y - (√23 / 3 +
      (-4 / (3 * √23) * (y 0 - 1) + -3 / (3 * √23) * (y 1 - 3)))| / ‖y - z‖)
      (𝓝 z) (𝓝 0) := by
  intro z
  have hz : 4 * z 0 ^ 2 + z 1 ^ 2 < 36 := by norm_num [z]
  have h := p710_l11 (definition_12_16_iff.mp (example_12_14 hz))
  obtain ⟨hx, hy⟩ := example_12_1 hz
  rw [p713_l18 hx, p713_l18 hy] at h
  norm_num [EllipsoidHeight, p711_l14, z] at h ⊢
  exact h

abbrev UpperEllipsoidTangentPlaneAtOneThree := figure_12_3

abbrev p734_l27 (z : Rn 2) := Real.sqrt |z 0 * z 1|

abbrev FoldedSurface := p734_l27

theorem exercise_12_4_1 : Continuous FoldedSurface := by
  have hc (i : Fin 2) : Continuous (fun z : Rn 2 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ((hc 0).mul (hc 1)).abs.sqrt

abbrev SquareRootProductIsContinuousEvenAtTheOrigin := exercise_12_4_1

theorem p735_l17 (t : ℝ) (ht : t ≠ 0) :
    FoldedSurface !₂[t, -t] / (|t| + |-t|) = 1 / 2 := by
  change Real.sqrt |t * -t| / (|t| + |-t|) = 1 / 2
  rw [abs_mul, abs_neg, Real.sqrt_mul_self (abs_nonneg t)]
  have ha := abs_pos.mpr ht
  field_simp
  <;> ring

abbrev AntidiagonalRelativeErrorIsOneHalf := p735_l17

theorem figure_12_4 :
    (∀ t : ℝ, FoldedSurface !₂[t, 0] = 0 ∧ FoldedSurface !₂[0, t] = 0 ∧
      FoldedSurface !₂[t, -t] = |t|) ∧
    ContinuousAt FoldedSurface 0 ∧ ¬ DifferentiableAt ℝ FoldedSurface 0 := by
  refine ⟨fun t => ?_, exercise_12_4_1.continuousAt, p739_l21.2⟩
  change √|t * 0| = 0 ∧ √|0 * t| = 0 ∧ √|t * -t| = |t|
  simp [abs_mul, ← sq, Real.sqrt_sq_eq_abs]

abbrev CoordinateFoldsAndAntidiagonalSection := figure_12_4

theorem example_12_15 :
    ContinuousAt FoldedSurface 0 ∧ (∀ i, HasPartialAt FoldedSurface i 0 0) ∧
    ¬ PlanarDifferentiability FoldedSurface 0 :=
  ⟨exercise_12_4_1.continuousAt, p739_l21.1,
    fun h => p739_l21.2 (definition_12_16_iff.mp h)⟩

abbrev ContinuousWithZeroPartialsButNoTangentPlane := example_12_15

theorem exercise_12_4_7 :
    ∃ (g ε : Rn 2 → ℝ), ContinuousAt g 0 ∧ (∀ i, HasPartialAt g i 0 0) ∧
      (∀ z, |g z - g 0| = Partial g 0 0 * z 0 + Partial g 1 0 * z 1 +
        ε z * (|z 0| + |z 1|)) ∧
      Tendsto (fun z => ε z * (|z 0| + |z 1|)) (𝓝 0) (𝓝 0) ∧
      ¬ Tendsto ε (𝓝 0) (𝓝 0) := by
  let ε (z : Rn 2) := FoldedSurface z / (|z 0| + |z 1|)
  have hzero : FoldedSurface 0 = 0 := by simp [FoldedSurface, p734_l27]
  have he (z : Rn 2) : ε z * (|z 0| + |z 1|) = FoldedSurface z := by
    apply div_mul_cancel_of_imp
    intro h
    have h₀ : z 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (z 1)]) (abs_nonneg _))
    simp [FoldedSurface, p734_l27, h₀]
  have hv (i : Fin 2) := p713_l18 (example_12_15.2.1 i)
  refine ⟨FoldedSurface, ε, example_12_15.1, example_12_15.2.1, fun z => ?_, ?_, fun ht => ?_⟩
  · simp only [he, hv, hzero, sub_zero, zero_mul, zero_add]
    exact abs_of_nonneg (Real.sqrt_nonneg _)
  · simp only [he]
    simpa only [hzero] using example_12_15.1.tendsto
  · apply example_12_15.2.2
    refine p733_l15.mpr ⟨fun i => ⟨0, example_12_15.2.1 i⟩, ε, by simp [ε], ht, fun z => ?_⟩
    simp only [zero_add, hzero, sub_zero, hv, zero_mul, he]

abbrev ErrorProductVanishesButTheCoefficientDoesNot := exercise_12_4_7

end Bruckner.ElementaryRealAnalysis.Chapter12
