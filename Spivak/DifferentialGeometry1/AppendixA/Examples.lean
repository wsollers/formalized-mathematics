import Spivak.DifferentialGeometry1.AppendixA.Ordinals
import Mathlib.Topology.Order.T5
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Ring

noncomputable section
namespace Spivak.DifferentialGeometry1.AppendixA
open Set

/-- Ordered carrier of the closed long ray, with the ordinal coordinate compared first. -/
abbrev p480_l21 := CountableOrdinals ×ₗ ↥(Ico (0 : ℝ) 1)
abbrev ClosedLongRay := @p480_l21

/-- Comparison on the closed long ray is lexicographic. -/
theorem p480_l22 (a b : CountableOrdinals) (x y : Ico (0 : ℝ) 1) :
    (toLex (a, x) : ClosedLongRay) < toLex (b, y) ↔ a < b ∨ a = b ∧ x < y :=
  Prod.Lex.toLex_lt_toLex
abbrev LongRayOrder := @p480_l22

/-- Positive-height coordinate identification for the sheet centered at a. -/
def p481_l19 (a : ℝ) (p : ℝ × ℝ) := (a + p.1 * p.2, p.2)
abbrev PrueferChart := @p481_l19

/-- At a common positive height the sheet points are identified exactly when the first coordinates match. -/
theorem p482_l02 (a b x x' y : ℝ) (_hy : 0 < y) :
    PrueferChart a (x,y) = PrueferChart b (x',y) ↔ a + x * y = b + x' * y := by
  simp [PrueferChart, p481_l19]
abbrev PrueferIdentification := @p482_l02

/-- The change of coordinates can be inverted at strictly positive heights. -/
theorem p482_l03 (a x y : ℝ) (hy : 0 < y) : PrueferChart a ((x-a)/y, y) = (x,y) := by
  change (a + (x-a)/y * y, y) = (x,y)
  rw [div_mul_cancel₀ _ hy.ne', add_comm a, sub_add_cancel]
abbrev PrueferInverse := @p482_l03

/-- Problem 3(e) · Every linearly ordered space with the order topology is normal. -/
theorem p483_l05 (X : Type*) [LinearOrder X] [TopologicalSpace X] [OrderTopology X] : NormalSpace X :=
  inferInstance
abbrev OrderNormality := @p483_l05

/-- The two signs specify the upper and lower shifts of the third coordinate. -/
def p488_l08 (a x y z : ℝ) := (a + y * x, y, if 0 < y then z + a else z - a)
abbrev KneserCharts := @p488_l08

/-- The choice of sheet which takes the upper height c to lower height zero. -/
theorem p488_l14 (c : ℝ) : (c - c / 2) - c / 2 = 0 := by ring
abbrev KneserCrossing := @p488_l14

end Spivak.DifferentialGeometry1.AppendixA
