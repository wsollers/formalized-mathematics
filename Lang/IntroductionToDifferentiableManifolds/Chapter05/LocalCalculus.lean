import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter05

open VectorField
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {V W : E → E} {n : ℕ} {r : ℕ∞ω}

theorem proposition_1_3_local (V W : E → E) (x : E) :
    lieBracket ℝ V W x = fderiv ℝ W x (V x) - fderiv ℝ V x (W x) := rfl
abbrev BracketInCoordinates := @proposition_1_3_local

theorem proposition_1_3_action {f : E → ℝ} (hf : ContDiffAt ℝ r f x) (hr : minSmoothness ℝ 2 ≤ r)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    fderiv ℝ f x (lieBracket ℝ V W x) =
      fderiv ℝ (fun y => fderiv ℝ f y (W y)) x (V x) -
      fderiv ℝ (fun y => fderiv ℝ f y (V y)) x (W x) :=
  fderiv_apply_lieBracket hf hr hW hV
abbrev BracketActsByCommutator := @proposition_1_3_action

theorem corollary_1_4_swap (V W : E → E) (x : E) : lieBracket ℝ V W x = -lieBracket ℝ W V x :=
  lieBracket_swap
abbrev BracketAntisymmetry := @corollary_1_4_swap

abbrev p131_l36 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E → E [⋀^Fin n]→L[ℝ] ℝ
abbrev CoordinateForm := @p131_l36

theorem proposition_3_4_add {α β : E → E [⋀^Fin n]→L[ℝ] ℝ} (ha : DifferentiableAt ℝ α x)
    (hb : DifferentiableAt ℝ β x) : extDeriv (α + β) x = extDeriv α x + extDeriv β x :=
  extDeriv_add ha hb
abbrev ExteriorDerivativeAdd := @proposition_3_4_add

theorem proposition_3_4_smul (c : ℝ) (α : E → E [⋀^Fin n]→L[ℝ] ℝ) :
    extDeriv (c • α) x = c • extDeriv α x := extDeriv_smul c α
abbrev ExteriorDerivativeScale := @proposition_3_4_smul

theorem proposition_3_5 {α : E → E [⋀^Fin n]→L[ℝ] ℝ} (h : ContDiff ℝ r α)
    (hr : minSmoothness ℝ 2 ≤ r) : extDeriv (extDeriv α) = 0 := extDeriv_extDeriv h hr
abbrev ExteriorDerivativeSquaresToZero := @proposition_3_5

abbrev p139_l12 (α : E → E [⋀^Fin n]→L[ℝ] ℝ) := extDeriv α = 0
abbrev ClosedForm := @p139_l12

end Lang.IntroductionToDifferentiableManifolds.Chapter05
