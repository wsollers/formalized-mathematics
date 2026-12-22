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
theorem p225_l12 {form : ModelForm E k} {x : E} (h : DifferentiableAt ℝ form x) (v : Fin (k + 1) → E) :
    extDeriv form x v = ∑ i, (-1) ^ i.val • fderiv ℝ (form · (i.removeNth v)) x (v i) :=
  extDeriv_apply h v
abbrev ExteriorFormula := @p225_l12

/-- Proposition 10(1) · Additivity at a differentiability point. -/
theorem p225_l28 {form other : ModelForm E k} {x : E}
    (hForm : DifferentiableAt ℝ form x) (hOther : DifferentiableAt ℝ other x) :
    extDeriv (form + other) x = extDeriv form x + extDeriv other x := extDeriv_add hForm hOther
abbrev ExteriorAdd := @p225_l28

/-- Proposition 10(3) · The second exterior derivative vanishes in coordinates. -/
theorem p225_l31 {form : ModelForm E k} (h : ContDiff ℝ r form) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (extDeriv form) = 0 := extDeriv_extDeriv h hr
abbrev ExteriorSquareZero := @p225_l31

/-- Proposition 16 · Naturality in vector-space coordinates. -/
theorem p232_l15 {form : ModelForm F k} {f : E → F} {x : E} (hForm : DifferentiableAt ℝ form (f x))
    (hf : ContDiffAt ℝ r f x) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (fun y => (form (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
      (extDeriv form (f x)).compContinuousLinearMap (fderiv ℝ f x) := extDeriv_pullback hForm hf hr
abbrev PullbackDerivative := @p232_l15

/-- A form with zero exterior derivative. -/
def p233_l05 (form : ModelForm E k) : Prop := extDeriv form = 0
abbrev ClosedForm := @p233_l05

/-- A positive-degree form with a smooth primitive. -/
def p233_l06 (form : ModelForm E (k + 1)) : Prop :=
  ∃ primitive : ModelForm E k, ContDiff ℝ ∞ primitive ∧ extDeriv primitive = form
abbrev ExactForm := @p233_l06

/-- Exact forms in coordinates are closed. -/
theorem p233_l10 {form : ModelForm E (k + 1)} (h : ExactForm form) : ClosedForm form := by
  obtain ⟨primitive, hSmooth, rfl⟩ := h
  apply ExteriorSquareZero hSmooth
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top
abbrev ExactImpliesClosed := @p233_l10

end Spivak.DifferentialGeometry1.Chapter07
