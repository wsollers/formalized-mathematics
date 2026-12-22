import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter07
open ContinuousAlternatingMap
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {r : WithTop ℕ∞}

/-- A form in vector-space coordinates, with regularity imposed separately. -/
abbrev p222_l20 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) := E → E [⋀^Fin k]→L[ℝ] ℝ
abbrev ModelForm := @p222_l20

/-- Coordinate exterior derivative as an alternating sum of directional derivatives. -/
theorem p225_l12 {ω : ModelForm E k} {x : E} (h : DifferentiableAt ℝ ω x) (v : Fin (k + 1) → E) :
    extDeriv ω x v = ∑ i, (-1) ^ i.val • fderiv ℝ (ω · (i.removeNth v)) x (v i) :=
  extDeriv_apply h v
abbrev ExteriorFormula := @p225_l12

/-- Proposition 10(1) · Additivity at a differentiability point. -/
theorem p225_l28 {ω η : ModelForm E k} {x : E} (h : DifferentiableAt ℝ ω x) (g : DifferentiableAt ℝ η x) :
    extDeriv (ω + η) x = extDeriv ω x + extDeriv η x := extDeriv_add h g
abbrev ExteriorAdd := @p225_l28

/-- Proposition 10(3) · The second exterior derivative vanishes in coordinates. -/
theorem p225_l31 {ω : ModelForm E k} (h : ContDiff ℝ r ω) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (extDeriv ω) = 0 := extDeriv_extDeriv h hr
abbrev ExteriorSquareZero := @p225_l31

/-- Proposition 16 · Naturality in vector-space coordinates. -/
theorem p232_l15 {ω : ModelForm F k} {f : E → F} {x : E} (hω : DifferentiableAt ℝ ω (f x))
    (hf : ContDiffAt ℝ r f x) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (fun y => (ω (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
      (extDeriv ω (f x)).compContinuousLinearMap (fderiv ℝ f x) := extDeriv_pullback hω hf hr
abbrev PullbackDerivative := @p232_l15

/-- A form with zero exterior derivative. -/
def p233_l05 (ω : ModelForm E k) : Prop := extDeriv ω = 0
abbrev ClosedForm := @p233_l05

/-- A positive-degree form with a smooth primitive. -/
def p233_l06 (ω : ModelForm E (k + 1)) : Prop := ∃ η : ModelForm E k, ContDiff ℝ ∞ η ∧ extDeriv η = ω
abbrev ExactForm := @p233_l06

/-- Exact forms in coordinates are closed. -/
theorem p233_l10 {ω : ModelForm E (k + 1)} (h : ExactForm ω) : ClosedForm ω := by
  obtain ⟨η, hη, rfl⟩ := h
  exact ExteriorSquareZero hη (by simp)
abbrev ExactImpliesClosed := @p233_l10

end Spivak.DifferentialGeometry1.Chapter07
