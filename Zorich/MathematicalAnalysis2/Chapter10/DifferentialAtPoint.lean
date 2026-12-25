import Zorich.MathematicalAnalysis2.Chapter10.NormedTransformationSpaces
import Mathlib.Analysis.Asymptotics.Defs

namespace Zorich.MathematicalAnalysis2.Chapter10
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  (E : Set X) (f : X → Y) (x : X)

-- The quotient in footnote 1 is taken only for nonzero increments
-- for which x + h belongs to the domain.
def admissibleIncrements : Set X := {h | h ≠ 0 ∧ x + h ∈ E}

-- PDF 78:49, including the displayed limit after the last text line.
theorem p078_l49 (α : X → Y) :
    α =o[𝓝[admissibleIncrements E x] 0] (fun h => h) ↔
      Tendsto (fun h => ‖α h‖ * ‖h‖⁻¹) (𝓝[admissibleIncrements E x] 0) (𝓝 0) := by
  have positive : ∀ᶠ h in 𝓝[admissibleIncrements E x] 0, 0 < ‖h‖ := by
    filter_upwards [self_mem_nhdsWithin] with h member
    exact norm_pos_iff.mpr member.1
  rw [isLittleO_iff, Metric.tendsto_nhds]
  constructor
  · intro small ε pos
    filter_upwards [small (half_pos pos), positive] with h bound nonzero
    rw [Real.dist_eq, sub_zero, ← div_eq_mul_inv, abs_of_nonneg (by positivity)]
    exact ((div_le_iff₀ nonzero).mpr bound).trans_lt (half_lt_self pos)
  intro limit ε pos
  filter_upwards [limit ε pos, positive] with h small nonzero
  rw [Real.dist_eq, sub_zero, ← div_eq_mul_inv, abs_of_nonneg (by positivity)] at small
  exact (div_le_iff₀ nonzero).mp small.le

-- PDF 78:8–10. The equality also holds for h = 0. Only the limit
-- excludes that increment. For x in E only values on E are used.
def formula_10_31 (L : continuousLinearSubspace K X Y) (α : X → Y) : Prop :=
  (∀ h, x + h ∈ E → f (x + h) - f x = L.val h + α h) ∧
    α =o[𝓝[admissibleIncrements E x] 0] (fun h => h)

-- Definition 1 asks for the existence of a continuous linear part.
def definition_10_3_1 (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y] : Prop :=
  x ∈ interior E ∧ ∃ (L : continuousLinearSubspace K X Y) (α : X → Y), formula_10_31 E f x L α

-- Definition 2 names the linear part itself, denoted df(x), Df(x), or f′(x).
def definition_10_3_2 (L : continuousLinearSubspace K X Y) : Prop :=
  x ∈ interior E ∧ ∃ α : X → Y, formula_10_31 E f x L α

abbrev RemainderRatioLimit := @p078_l49
abbrev IncrementWithLinearPart := @formula_10_31
abbrev DifferentiableAtInteriorPoint := @definition_10_3_1
abbrev IsDifferentialAt := @definition_10_3_2

end Zorich.MathematicalAnalysis2.Chapter10
