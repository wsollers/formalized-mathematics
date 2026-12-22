import OSearcoid.MetricSpaces.Chapter01.Examples
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Chapter01
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {S T : Set X}

theorem p040_l14 (center : Euclidean 2) {radius : ℝ} (nonnegative : 0 ≤ radius) :
    IsGreatest (image2 dist (sphere center radius) (sphere center radius)) (2 * radius) := by
  obtain ⟨direction, nonzero⟩ := exists_ne (0 : Euclidean 2)
  let offset := radius • ‖direction‖⁻¹ • direction
  have length : ‖offset‖ = radius := by
    simp [offset, norm_smul, abs_of_nonneg nonnegative, mul_assoc, nonzero]
  constructor
  · refine ⟨center + offset, by simp [length], center - offset, by simp [length], ?_⟩
    rw [dist_eq_norm, show center + offset - (center - offset) = offset + offset by abel,
      ← two_smul ℝ, norm_smul, length]
    norm_num
  rintro _ ⟨a, memberA, b, memberB, rfl⟩
  rw [← Metric.diam_sphere_eq center nonnegative]
  exact dist_le_diam_of_mem isBounded_sphere memberA memberB
abbrev CircleDiameterAttained := @p040_l14

def definition_2_1_1 (S : Set X) : EReal :=
  ⨆ x ∈ S, ⨆ y ∈ S, (dist x y : EReal)
abbrev Diameter {X : Type*} [MetricSpace X] := @definition_2_1_1 X _

theorem dist_le_diameter {x y : X} (memberX : x ∈ S) (memberY : y ∈ S) :
    (dist x y : EReal) ≤ Diameter S :=
  le_iSup₂_of_le x memberX (le_iSup₂_of_le y memberY le_rfl)

theorem cast_edist (x y : X) : (edist x y : EReal) = (dist x y : EReal) := by
  rw [edist_dist, EReal.coe_ennreal_ofReal, max_eq_left dist_nonneg]

theorem diameter_nonempty (inhabited : S.Nonempty) : Diameter S = (ediam S : EReal) := by
  obtain ⟨point, member⟩ := inhabited
  have nonnegative : 0 ≤ Diameter S :=
    (EReal.coe_nonneg.mpr dist_nonneg).trans (dist_le_diameter member member)
  apply le_antisymm
  · refine iSup₂_le fun x memberX => iSup₂_le fun y memberY => ?_
    rw [← cast_edist]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (edist_le_ediam_of_mem memberX memberY)
  rw [← EReal.coe_toENNReal nonnegative, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine ediam_le fun x memberX y memberY => ?_
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal nonnegative, cast_edist]
  exact dist_le_diameter memberX memberY

theorem example_2_1_2_empty (X : Type*) [MetricSpace X] : Diameter (∅ : Set X) = ⊥ := by
  simp [Diameter, definition_2_1_1]
abbrev EmptyDiameter := @example_2_1_2_empty

theorem example_2_1_2_singleton (x : X) : Diameter {x} = 0 := by
  simp [Diameter, definition_2_1_1]
abbrev SingletonDiameter := @example_2_1_2_singleton

theorem example_2_1_2_positive (large : S.Nontrivial) : 0 < Diameter S := by
  rw [diameter_nonempty large.nonempty, EReal.coe_ennreal_pos, ediam_pos_iff]
  exact large
abbrev PositiveDiameterOfDistinctPoints := @example_2_1_2_positive

theorem theorem_2_1_3 (included : S ⊆ T) : Diameter S ≤ Diameter T :=
  iSup₂_le fun _ memberX => iSup₂_le fun _ memberY =>
    dist_le_diameter (included memberX) (included memberY)
abbrev DiameterMonotone := @theorem_2_1_3

def upperEnd (A : Set ℝ) : EReal := ⨆ x ∈ A, (x : EReal)
def lowerEnd (A : Set ℝ) : EReal := ⨅ x ∈ A, (x : EReal)

theorem le_upperEnd {A : Set ℝ} {x : ℝ} (member : x ∈ A) : (x : EReal) ≤ upperEnd A :=
  le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ A) => (y : EReal)) x member

theorem lowerEnd_le {A : Set ℝ} {x : ℝ} (member : x ∈ A) : lowerEnd A ≤ (x : EReal) :=
  iInf₂_le (f := fun (y : ℝ) (_ : y ∈ A) => (y : EReal)) x member

theorem theorem_2_1_4 (A : Set ℝ) : Diameter A = upperEnd A - lowerEnd A := by
  apply le_antisymm
  · refine iSup₂_le fun x memberX => iSup₂_le fun y memberY => ?_
    rw [Real.dist_eq]
    rcases le_total y x with order | order
    · rw [abs_of_nonneg (sub_nonneg.mpr order), EReal.coe_sub]
      exact EReal.sub_le_sub (le_upperEnd memberX) (lowerEnd_le memberY)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr order), EReal.coe_sub]
    exact EReal.sub_le_sub (le_upperEnd memberY) (lowerEnd_le memberX)
  by_cases infinite : Diameter A = ⊤
  · rw [infinite]; exact le_top
  rcases A.eq_empty_or_nonempty with rfl | ⟨point, member⟩
  · simp [upperEnd, lowerEnd, example_2_1_2_empty]
  have notBottom : Diameter A ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (dist_le_diameter member member)
  apply EReal.sub_le_of_le_add
  refine iSup₂_le fun x memberX => ?_
  rw [add_comm, ← EReal.sub_le_iff_le_add (.inl notBottom) (.inl infinite)]
  refine le_iInf₂ fun y memberY => EReal.sub_le_of_le_add' ?_
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot y)) (.inl (EReal.coe_ne_top y)),
    ← EReal.coe_sub]
  exact (EReal.coe_le_coe_iff.mpr (le_abs_self (x - y))).trans (dist_le_diameter memberX memberY)
abbrev RealDiameterByExtrema := theorem_2_1_4

theorem example_2_1_5_bounded {a b : ℝ} (order : a < b) :
    Diameter (Ioo a b) = ↑(b - a) ∧ Diameter (Ico a b) = ↑(b - a) ∧
    Diameter (Ioc a b) = ↑(b - a) ∧ Diameter (Icc a b) = ↑(b - a) := by
  have width : (ENNReal.ofReal (b - a) : EReal) = ↑(b - a) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr order.le)]
  rw [diameter_nonempty (nonempty_Ioo.mpr order), diameter_nonempty (nonempty_Ico.mpr order),
    diameter_nonempty (nonempty_Ioc.mpr order), diameter_nonempty (nonempty_Icc.mpr order.le),
    Real.ediam_Ioo, Real.ediam_Ico, Real.ediam_Ioc, Real.ediam_Icc, width]
  exact ⟨rfl, rfl, rfl, rfl⟩
abbrev BoundedIntervalDiameters := @example_2_1_5_bounded

theorem example_2_1_5_unbounded (a b : ℝ) :
    Diameter (Ioi a) = ⊤ ∧ Diameter (Ici a) = ⊤ ∧ Diameter (Iio b) = ⊤ ∧
    Diameter (Iic b) = ⊤ ∧ Diameter (univ : Set ℝ) = ⊤ := by
  have infinite {A : Set ℝ} (unbounded : ¬ Bornology.IsBounded A) : Diameter A = ⊤ := by
    rcases A.eq_empty_or_nonempty with rfl | inhabited
    · exact (unbounded (by simp)).elim
    rw [diameter_nonempty inhabited, ediam_of_unbounded unbounded, EReal.coe_ennreal_top]
  exact ⟨infinite fun h => (p026_l54.1 a).1 h.bddAbove,
    infinite fun h => (p026_l54.1 a).2.1 h.bddAbove,
    infinite fun h => (p026_l54.1 b).2.2.1 h.bddBelow,
    infinite fun h => (p026_l54.1 b).2.2.2 h.bddBelow,
    infinite fun h => p026_l54.2.1 h.bddAbove⟩
abbrev UnboundedIntervalDiameters := example_2_1_5_unbounded

theorem example_2_1_5_degenerate (a : ℝ) : Diameter (Icc a a) = 0 := by
  rw [Icc_self, example_2_1_2_singleton]
abbrev DegenerateIntervalDiameter := example_2_1_5_degenerate

theorem p040_l16 {a b : ℝ} (order : a < b) :
    ¬ ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, (dist x y : EReal) = Diameter (Ioo a b) := by
  rintro ⟨x, ⟨leftX, rightX⟩, y, ⟨leftY, rightY⟩, attained⟩
  rw [(example_2_1_5_bounded order).1, Real.dist_eq, EReal.coe_eq_coe_iff] at attained
  exact (abs_lt.mpr (by constructor <;> linarith : -(b - a) < x - y ∧ x - y < b - a)).ne attained
abbrev OpenIntervalDiameterNotAttained := @p040_l16

end OSearcoid.MetricSpaces.Chapter02
