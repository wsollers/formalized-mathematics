import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Relative derivatives on a closed interval in §3.7. -/

namespace Tao.Analysis2.Chapter03

open Set

/-- The derivative is relative to the interval. Each point, including
an endpoint, must be a limit of other points in the interval. -/
def IntervalPrimitive (a b : ℝ) (d f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, x ∈ closure (Icc a b \ {x}) ∧ HasDerivWithinAt f (d x) (Icc a b) x

end Tao.Analysis2.Chapter03
