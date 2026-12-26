import Zorich.MathematicalAnalysis2.Chapter10.ZeroDerivativeConvex
import Mathlib.Topology.Connected.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y}

-- PDF 96:46–47. Supplied solution. As in part (a), any sufficiently
-- short segment from z to a nearby point gives equal values. Thus
-- each level set and its complement in U are open.
theorem exercise_10_4_4_b (domain : IsOpen U) (connected : IsPreconnected U)
    (zero : ∀ z ∈ U, definition_10_3_2 U f z (0 : continuousLinearSubspace K X Y)) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  have openLevels (P : Y → Prop) : IsOpen {z | z ∈ U ∧ P (f z)} := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨member, holds⟩
    obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp domain z member
    refine ⟨r, positive, ?_⟩
    intro w near
    have segment (t : ℝ) (parameter : t ∈ Icc (0 : ℝ) 1) :
        segmentPoint K z (w - z) t ∈ U := by
      apply inside
      rw [Metric.mem_ball, dist_eq_norm, segmentPoint, add_sub_cancel_left, norm_smul,
        RCLike.norm_ofReal, abs_of_nonneg parameter.1]
      rw [Metric.mem_ball, dist_eq_norm] at near
      exact (mul_le_of_le_one_left (norm_nonneg _) parameter.2).trans_lt near
    have same := equalOnSegmentOfZeroDifferential domain zero segment
    exact ⟨inside near, same ▸ holds⟩
  intro x first y second
  by_contra different
  let level := {z | z ∈ U ∧ f x = f z}
  let outside := {z | z ∈ U ∧ f x ≠ f z}
  have cover : U ⊆ level ∪ outside := by
    intro z member
    exact (eq_or_ne (f x) (f z)).imp (fun same => ⟨member, same⟩) (fun ne => ⟨member, ne⟩)
  obtain ⟨z, _, same, other⟩ := connected level outside
    (openLevels (fun v => f x = v)) (openLevels (fun v => f x ≠ v))
    cover ⟨x, first, first, rfl⟩ ⟨y, second, second, different⟩
  exact other.2 same.2

abbrev ConstantOnDomainOfZeroDerivative := @exercise_10_4_4_b

end Zorich.MathematicalAnalysis2.Chapter10
