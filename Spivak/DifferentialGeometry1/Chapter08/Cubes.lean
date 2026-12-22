import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter08
open MeasureTheory Set
variable {M : Type*}

/-- Oriented integral of a pulled-back one-variable coefficient. -/
def p256_l02 (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, f t
abbrev LineCoefficientIntegral := @p256_l02

/-- Reversing the limits negates the coefficient integral. -/
theorem p257_l02 (f : ℝ → ℝ) (a b : ℝ) : LineCoefficientIntegral f b a = -LineCoefficientIntegral f a b :=
  intervalIntegral.integral_symm a b
abbrev ReverseOrientation := @p257_l02

/-- Parameter domain of a singular cube, before imposing smoothness on its map. -/
abbrev p261_l15 (k : ℕ) := Fin k → ↥(Icc (0 : ℝ) 1)
abbrev UnitCube := @p261_l15

/-- Formal finite integer combinations of cubes of a fixed degree. -/
abbrev p263_l18 (C : Type*) := C →₀ ℤ
abbrev Chains := @p263_l18

/-- Extend the integral on cubes by weighting with the integer multiplicities. -/
def p263_l25 {C : Type*} (I : C → ℝ) (c : Chains C) := c.sum (fun σ n => (n : ℝ) * I σ)
abbrev ChainIntegral := @p263_l25

/-- The degree-zero boundary sums the point multiplicities. -/
def p265_l13 (c : Chains M) := c.sum (fun _ n => n)
abbrev Augmentation := @p265_l13

/-- Boundary of the interval with ordered endpoints. -/
def p265_l18 (p q : M) : Chains M := Finsupp.single q 1 - Finsupp.single p 1
abbrev IntervalBoundary := @p265_l18

/-- The boundary of any loop is zero. -/
theorem p265_l19 (p : M) : IntervalBoundary p p = 0 := sub_self _
abbrev LoopBoundary := @p265_l19

/-- Double boundary of a square with the indicated four corner terms. -/
theorem p265_l22 (p q r s : M) : IntervalBoundary q r - IntervalBoundary s r -
    IntervalBoundary p s + IntervalBoundary p q = 0 := by
  unfold IntervalBoundary p265_l18
  abel
abbrev SquareCancellation := @p265_l22

/-- Theorem 4 · The one-dimensional Stokes identity. -/
theorem p270_l02 {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t)
    (hi : IntervalIntegrable g volume a b) : LineCoefficientIntegral g a b = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt h hi
abbrev IntervalStokes := @p270_l02

/-- The unsigned density of an alternating form at one point. -/
def p273_l05 {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (ω : V [⋀^Fin n]→ₗ[ℝ] ℝ)
    (v : Fin n → V) := |ω v|
abbrev UnsignedVolume := @p273_l05

/-- The density is nonnegative on any list of vectors. -/
theorem p273_l07 {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (ω : V [⋀^Fin n]→ₗ[ℝ] ℝ)
    (v : Fin n → V) : 0 ≤ UnsignedVolume ω v := abs_nonneg _
abbrev VolumeNonnegative := @p273_l07

end Spivak.DifferentialGeometry1.Chapter08
