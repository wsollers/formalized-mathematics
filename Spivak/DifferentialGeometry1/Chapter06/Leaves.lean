import Mathlib.Data.Set.Lattice

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter06
open Set
variable {M F : Type*}

/-- A level set of the transverse coordinates in a chart domain. -/
def p209_l19 (U : Set M) (y : M → F) (a : F) := {p ∈ U | y p = a}
abbrev Slice := @p209_l19

/-- The union of all slices is the chart domain. -/
theorem p209_l19_cover (U : Set M) (y : M → F) : (⋃ a, Slice U y a) = U := by
  ext p
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact ha.1
  · exact fun hp => mem_iUnion.mpr ⟨y p, hp, rfl⟩
abbrev SlicesCover := @p209_l19_cover

/-- Distinct transverse coordinates give disjoint slices in a single chart. -/
theorem p209_l19_disjoint (U : Set M) (y : M → F) {a b : F} (h : a ≠ b) : Disjoint (Slice U y a) (Slice U y b) :=
  Set.disjoint_left.mpr fun _ ha hb => h (ha.2.symm.trans hb.2)
abbrev DifferentSlicesDisjoint := @p209_l19_disjoint

end Spivak.DifferentialGeometry1.Chapter06
