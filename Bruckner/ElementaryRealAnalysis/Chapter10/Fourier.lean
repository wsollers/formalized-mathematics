import Bruckner.ElementaryRealAnalysis.Chapter03.SummabilityMethods
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannClasses
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! §10.8. Real Fourier series. The constant term is half the zeroth
cosine coefficient; the sine coefficient at zero plays no role. Partial
sums and their means include index zero. No convergence is built in. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Real Chapter08

abbrev p652_l07 (a b : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a 0 / 2 + ∑ k ∈ Finset.range n,
    (a (k + 1) * cos (((k : ℝ) + 1) * t) + b (k + 1) * sin (((k : ℝ) + 1) * t))

abbrev TrigPartial := p652_l07

abbrev p652_l20 (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (1 / π) * ∫ t in -π..π, f t * cos (j * t)

abbrev CosineCoeff := p652_l20

abbrev p652_l26 (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (1 / π) * ∫ t in -π..π, f t * sin (j * t)

abbrev SineCoeff := p652_l26

abbrev definition_10_35 (f : ℝ → ℝ) := TrigPartial (CosineCoeff f) (SineCoeff f)

abbrev FourierPartial := definition_10_35

theorem exercise_10_8_2 {f : ℝ → ℝ} (hf : RiemannIntegrable f (-π) π) (j : ℕ) :
    HasRiemannIntegral (fun t => f t * cos (j * t)) (-π) π (π * CosineCoeff f j) ∧
    HasRiemannIntegral (fun t => f t * sin (j * t)) (-π) π (π * SineCoeff f j) := by
  have hp : -π < π := neg_lt_self pi_pos
  have hc : Continuous (fun t : ℝ => (j : ℝ) * t) := continuous_const.mul continuous_id
  refine ⟨(riemannIntegral_iff (exercise_8_6_2 hf (p533_l42 hp (Real.continuous_cos.comp hc).continuousOn))).mpr ?_,
    (riemannIntegral_iff (exercise_8_6_2 hf (p533_l42 hp (Real.continuous_sin.comp hc).continuousOn))).mpr ?_⟩
  · rw [CosineCoeff, p652_l20, ← mul_assoc, one_div, mul_inv_cancel₀ pi_ne_zero, one_mul]
    rfl
  · rw [SineCoeff, p652_l26, ← mul_assoc, one_div, mul_inv_cancel₀ pi_ne_zero, one_mul]
    rfl

abbrev FourierCoefficientIntegralsExistForRiemannIntegrableFunctions := @exercise_10_8_2

theorem p654_l32 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-π) π)) (j : ℕ) :
    HasRiemannIntegral (fun t => f t * cos (j * t)) (-π) π (π * CosineCoeff f j) ∧
    HasRiemannIntegral (fun t => f t * sin (j * t)) (-π) π (π * SineCoeff f j) :=
  exercise_10_8_2 (p533_l42 (neg_lt_self pi_pos) hf) j

abbrev ContinuousFourierDataHaveOrdinaryCoefficientIntegrals := @p654_l32

abbrev p656_l20 (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Chapter03.InitialArithmeticMean (fun j => FourierPartial f j x) n

abbrev FejerMean := p656_l20

abbrev p659_l09 (n : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + ∑ k ∈ Finset.range n, cos (((k : ℝ) + 1) * t)

abbrev DirichletKernel := p659_l09

abbrev p660_l05 (n : ℕ) (t : ℝ) : ℝ :=
  Chapter03.InitialArithmeticMean (fun j => DirichletKernel j t) n

abbrev FejerKernel := p660_l05

end Bruckner.ElementaryRealAnalysis.Chapter10
