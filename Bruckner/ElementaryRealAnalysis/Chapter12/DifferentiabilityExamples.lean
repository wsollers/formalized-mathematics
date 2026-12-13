import Bruckner.ElementaryRealAnalysis.Chapter07.DiscontinuousDerivative
import Bruckner.ElementaryRealAnalysis.Chapter12.TangentLines
import Bruckner.ElementaryRealAnalysis.Chapter12.LinearApproximation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! §§12.4.2–3. The rational example has the wrong slope on a diagonal.
Composing the one-variable wave with coordinate addition makes both
partials discontinuous without losing total differentiability. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter
open scoped Topology

abbrev p737_l32 (z : Rn 2) : ℝ :=
  (z 0 ^ 3 - z 0 * z 1 ^ 2) / (z 0 ^ 2 + z 1 ^ 2)

abbrev CubicOverSquaredRadius := p737_l32

private theorem cubicOffOrigin {z : Rn 2} (hz : z ≠ 0) :
    DifferentiableAt ℝ CubicOverSquaredRadius z := by
  have hd (i : Fin 2) : DifferentiableAt ℝ (fun y : Rn 2 => y i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hn : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hden : DifferentiableAt ℝ (fun y : Rn 2 => y 0 ^ 2 + y 1 ^ 2) z :=
    ((hd 0).pow 2).add ((hd 1).pow 2)
  have hnum : DifferentiableAt ℝ (fun y : Rn 2 => y 0 ^ 3 - y 0 * y 1 ^ 2) z :=
    ((hd 0).pow 3).sub ((hd 0).mul ((hd 1).pow 2))
  unfold CubicOverSquaredRadius p737_l32
  simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using hnum.mul (hden.inv hn)

theorem exercise_12_4_4 :
    Continuous CubicOverSquaredRadius ∧
    (∀ z i, ∃ a, HasPartialAt CubicOverSquaredRadius i z a) ∧
    ¬ DifferentiableAt ℝ CubicOverSquaredRadius 0 := by
  have hx : HasPartialAt CubicOverSquaredRadius 0 0 1 := by
    apply (p711_l40 _ _ _).1.mpr
    apply (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    change ((0 + t) ^ 3 - (0 + t) * 0 ^ 2) / ((0 + t) ^ 2 + 0 ^ 2) = t
    by_cases ht : t = 0
    · simp [ht]
    · simp only [zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero]
      field_simp
      <;> ring
  have hy : HasPartialAt CubicOverSquaredRadius 1 0 0 := by
    apply (p711_l40 _ _ _).2.mpr
    simpa [CubicOverSquaredRadius, p737_l32] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  refine ⟨continuous_iff_continuousAt.mpr fun z => ?_, fun z i => ?_, fun hd => ?_⟩
  · by_cases hz : z = 0
    · subst z
      have h₀ : CubicOverSquaredRadius 0 = 0 := by simp [CubicOverSquaredRadius, p737_l32]
      change Tendsto CubicOverSquaredRadius (𝓝 0) (𝓝 (CubicOverSquaredRadius 0))
      rw [h₀, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.norm.tendsto' 0 0 (by simp))
      change ‖CubicOverSquaredRadius y‖ ≤ ‖y 0‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, CubicOverSquaredRadius, p737_l32,
        show y 0 ^ 3 - y 0 * y 1 ^ 2 = y 0 * (y 0 ^ 2 - y 1 ^ 2) by ring,
        abs_div, abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1)))]
      have hb : |y 0 ^ 2 - y 1 ^ 2| ≤ y 0 ^ 2 + y 1 ^ 2 :=
        abs_le.mpr ⟨by linarith [sq_nonneg (y 0)], by linarith [sq_nonneg (y 1)]⟩
      rcases (add_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1))).eq_or_lt with he | hp
      · rw [← he, div_zero]
        exact abs_nonneg _
      · exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    · exact (cubicOffOrigin hz).continuousAt
  · by_cases hz : z = 0
    · subst z
      fin_cases i
      · exact ⟨_, hx⟩
      · exact ⟨_, hy⟩
    · exact ⟨_, (cubicOffOrigin hz).hasFDerivAt.hasLineDerivAt (Axis i)⟩
  · let v : Rn 2 := !₂[1, 1]
    have hdiag : HasLineDerivAt ℝ CubicOverSquaredRadius 0 0 v := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      refine Eventually.of_forall fun t => ?_
      dsimp only
      rw [zero_add]
      change ((t * 1) ^ 3 - (t * 1) * (t * 1) ^ 2) / ((t * 1) ^ 2 + (t * 1) ^ 2) = 0
      rw [pow_succ, mul_comm ((t * 1) ^ 2), sub_self, zero_div]
    have he := (hd.hasFDerivAt.hasLineDerivAt v).unique hdiag
    rw [p736_l13 hd, Fin.sum_univ_two, p713_l18 hx, p713_l18 hy] at he
    norm_num [v] at he

abbrev ContinuousRationalSurfaceWithIncompatibleDiagonalSlope := exercise_12_4_4

theorem p738_l30 {a b h k ε Δ : ℝ}
    (he : Δ = a * h + b * k + ε * (|h| + |k|)) :
    |Δ| ≤ |a| * |h| + |b| * |k| + |ε| * (|h| + |k|) := by
  rw [he]
  calc
    _ ≤ |a * h + b * k| + |ε * (|h| + |k|)| := abs_add_le _ _
    _ ≤ |a * h| + |b * k| + |ε * (|h| + |k|)| := add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by simp only [abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg h) (abs_nonneg k))]

abbrev AbsoluteBoundOnAnAffineIncrementWithError := @p738_l30

theorem p739_l08 {g : Rn 2 → ℝ} {z : Rn 2} {a b : ℝ} {r : Rn 2 → ℝ}
    (he : ∀ h : Rn 2, g (z + h) - g z = a * h 0 + b * h 1 + r h)
    (hr : Tendsto r (𝓝 0) (𝓝 0)) : ContinuousAt g z := by
  have ht (i : Fin 2) : Tendsto (fun h : Rn 2 => h i) (𝓝 0) (𝓝 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _
  have h : Tendsto (fun h => g (z + h) - g z) (𝓝 0) (𝓝 0) := by
    simp_rw [he]
    simpa using (((ht 0).const_mul a).add ((ht 1).const_mul b)).add hr
  change Tendsto g (𝓝 z) (𝓝 (g z))
  have hs : Tendsto (fun y => y - z) (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 z)).sub_const z
  have hz (y : Rn 2) : z + (y - z) = y := by rw [add_comm, sub_add_cancel]
  simpa [Function.comp_def, hz] using (h.comp hs).add_const (g z)

abbrev AVanishingAbsoluteRemainderSufficesForContinuity := @p739_l08

theorem exercise_12_4_8 :
    ∃ g : Rn 2 → ℝ, Differentiable ℝ g ∧ ∀ i, ¬ ContinuousAt (Partial g i) 0 := by
  let L : Rn 2 →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  let g := Chapter07.QuadraticSineWave
  have hd (z : Rn 2) : HasFDerivAt (g ∘ L) (deriv g (L z) • L) z :=
    (Chapter07.example_7_17.1 (L z)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt
  have he (i : Fin 2) : L (Axis i) = 1 := by
    fin_cases i <;> simp [L, Axis, p713_l04, EuclideanSpace.single_apply]
  have hp (i : Fin 2) (z : Rn 2) : Partial (g ∘ L) i z = deriv g (L z) := by
    rw [← note_278_coefficients (hd z) i, ContinuousLinearMap.smul_apply, he, smul_eq_mul, mul_one]
  refine ⟨g ∘ L, fun z => (hd z).differentiableAt, fun i hc => ?_⟩
  have ht : Tendsto (fun t : ℝ => t • Axis (0 : Fin 2)) (𝓝 0) (𝓝 0) := by
    change Tendsto ((id : ℝ → ℝ) • fun _ : ℝ => Axis (0 : Fin 2)) _ _
    simpa [Pi.smul_def, id_eq] using (continuous_id.smul (continuous_const (y := Axis (0 : Fin 2)))).tendsto (0 : ℝ)
  have hw : ContinuousAt (deriv g) 0 := by
    change Tendsto (deriv g) (𝓝 0) (𝓝 (deriv g 0))
    have H := hc.tendsto.comp ht
    simp only [Function.comp_apply, Function.comp_def] at H
    simp only [Function.comp_def] at hp
    simpa [hp, map_smul, he] using H
  exact (Chapter07.example_7_17.2 0).mp hw rfl

abbrev BothPartialFunctionsCanBeDiscontinuousAtTheOrigin := exercise_12_4_8

end Bruckner.ElementaryRealAnalysis.Chapter12
