import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter09
variable {M : Type*}

/-- Pointwise constraints on a variation with fixed endpoints. -/
def p338_l22 (γ : ℝ → M) (a b ε : ℝ) (α : ℝ → ℝ → M) : Prop :=
  0 < ε ∧ Set.EqOn (α 0) γ (Set.Icc a b) ∧ ∀ u ∈ Set.Ioo (-ε) ε, α u a = γ a ∧ α u b = γ b
abbrev FixedEndConditions := @p338_l22

/-- Energy of a path given its speed function. -/
def p339_l15 (v : ℝ → ℝ) (a b : ℝ) := (∫ t in a..b, v t ^ 2) / 2
abbrev EnergyFromSpeed := @p339_l15

/-- Energy of a constant-speed path. -/
theorem p339_l15_const (v a b : ℝ) : EnergyFromSpeed (fun _ => v) a b = (b - a) * v ^ 2 / 2 := by
  simp [EnergyFromSpeed, p339_l15, intervalIntegral.integral_const]
abbrev ConstantSpeedEnergy := @p339_l15_const

/-- Evaluation of the given geodesic family at unit time on its admitted domain. -/
def p349_l10 {V : Type*} (γ : V → ℝ → M) (v : V) := γ v 1
abbrev ExponentialAtOne := @p349_l10

/-- The extension property for a specified geodesic predicate, including agreement on the full interval. -/
def p356_l15 (geodesic : (ℝ → M) → Set ℝ → Prop) : Prop := ∀ (γ : ℝ → M) (a b : ℝ),
  a ≤ b → geodesic γ (Set.Icc a b) → ∃ c, geodesic c Set.univ ∧ Set.EqOn c γ (Set.Icc a b)
abbrev GeodesicExtension := @p356_l15

end Spivak.DifferentialGeometry1.Chapter09
