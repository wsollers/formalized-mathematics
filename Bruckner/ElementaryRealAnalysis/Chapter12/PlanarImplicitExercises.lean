import Bruckner.ElementaryRealAnalysis.Chapter12.PlanarImplicit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-! Exercises 12.6.1–2. The first proof supplies existence by Theorem
12.40. The second differentiates the scalar identity itself, independently
of the implicit-function derivative formula. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set Real
open scoped Topology

abbrev exercise_12_6_1_function (z : Rn 2) : ℝ :=
  z 0 ^ 2 * z 1 ^ 2 + 2 * exp (z 0 * z 1) - 4 - 2 * exp 2

abbrev ExponentialProductEquation := exercise_12_6_1_function

theorem exercise_12_6_1_data :
    ContDiff ℝ 1 ExponentialProductEquation ∧ ExponentialProductEquation !₂[1, 2] = 0 ∧
    HasPartialAt ExponentialProductEquation 0 !₂[1, 2] (8 + 4 * exp 2) ∧
    HasPartialAt ExponentialProductEquation 1 !₂[1, 2] (4 + 2 * exp 2) := by
  have hp (i : Fin 2) : ContDiff ℝ 1 (fun z : Rn 2 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ⟨?_, ?_, ChainExamples.sliceX.mpr ?_, ChainExamples.sliceY.mpr ?_⟩
  · exact (((((hp 0).pow 2).mul ((hp 1).pow 2)).add
      ((contDiff_const (c := (2 : ℝ))).mul ((hp 0).mul (hp 1)).exp)).sub
        (contDiff_const (c := (4 : ℝ)))).sub (contDiff_const (c := 2 * exp 2))
  · change (1 : ℝ) ^ 2 * 2 ^ 2 + 2 * exp (1 * 2) - 4 - 2 * exp 2 = 0
    norm_num <;> ring
  · have hx := (ChainExamples.square 1).mul_const ((2 : ℝ) ^ 2)
    have he := ((hasDerivAt_id' (1 : ℝ)).mul_const 2).exp.const_mul 2
    exact (((hx.fun_add he).sub_const 4).sub_const (2 * exp 2)).congr_deriv
      (by norm_num <;> ring)
  · have hy := (ChainExamples.square 2).const_mul ((1 : ℝ) ^ 2)
    have he := ((hasDerivAt_id' (2 : ℝ)).const_mul 1).exp.const_mul 2
    exact (((hy.fun_add he).sub_const 4).sub_const (2 * exp 2)).congr_deriv
      (by norm_num <;> ring)

abbrev ExponentialProductEquationAtOneTwo := exercise_12_6_1_data

theorem exercise_12_6_1 :
    ∃ r : ℝ, 0 < r ∧ ∃ φ : ℝ → ℝ,
      let I := Ioo (1 - r) (1 + r)
      (1 : ℝ) ∈ I ∧ φ 1 = 2 ∧ ContDiffOn ℝ 1 φ I ∧
      SolvesPlanarEquationOn ExponentialProductEquation φ I ∧
      HasDerivAt φ (-2) 1 ∧ deriv φ 1 = -2 := by
  obtain ⟨hc, hz, hx, hy⟩ := exercise_12_6_1_data
  have hp : 0 < 4 + 2 * exp 2 := by positivity
  have hn : Partial ExponentialProductEquation 1 !₂[1, 2] ≠ 0 := by
    rw [p713_l18 hy]
    exact hp.ne'
  obtain ⟨r, hr, _, _, φ, hI, hφ, hC, hsol, _, hder⟩ :=
    theorem_12_40 isOpen_univ hc.contDiffOn (mem_univ _) hz hn
  have h := (hder 1 hI).2.2.1
  rw [hφ, p713_l18 hx, p713_l18 hy] at h
  have hd : HasDerivAt φ (-2) 1 := h.congr_deriv ((div_eq_iff hp.ne').mpr (by ring))
  exact ⟨r, hr, φ, hI, hφ, hC, hsol, hd, hd.deriv⟩

abbrev ExponentialProductHasLocalSolutionWithSlopeMinusTwo := exercise_12_6_1

theorem exercise_12_6_2 {φ : ℝ → ℝ} (hφ : φ 1 = 2) (hd : DifferentiableAt ℝ φ 1)
    (hz : ∀ᶠ x in 𝓝 (1 : ℝ), x ^ 2 * φ x ^ 2 + 2 * exp (x * φ x) - 4 - 2 * exp 2 = 0) :
    (4 + 2 * exp 2) * (2 + deriv φ 1) = 0 ∧ deriv φ 1 = -2 := by
  have hx := hasDerivAt_id' (1 : ℝ)
  have hsq := (hx.fun_pow 2).fun_mul (hd.hasDerivAt.fun_pow 2)
  have he := (hx.fun_mul hd.hasDerivAt).exp.const_mul 2
  have hdiff :
      HasDerivAt (fun x => x ^ 2 * φ x ^ 2 + 2 * exp (x * φ x) - 4 - 2 * exp 2)
        ((4 + 2 * exp 2) * (2 + deriv φ 1)) 1 :=
    (((hsq.fun_add he).sub_const 4).sub_const (2 * exp 2)).congr_deriv
      (by norm_num [hφ] <;> ring)
  have h₀ := hdiff.unique ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz)
  have hpos : 0 < 4 + 2 * exp 2 := by positivity
  have h := (mul_eq_zero.mp h₀).resolve_left hpos.ne'
  exact ⟨h₀, by linarith⟩

abbrev DifferentiateTheExponentialProductIdentityDirectly := @exercise_12_6_2

end Bruckner.ElementaryRealAnalysis.Chapter12
