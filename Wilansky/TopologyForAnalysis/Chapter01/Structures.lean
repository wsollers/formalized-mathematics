import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
universe u v

abbrev p027_l31 (rules : Type u → Type v) := Σ carrier, rules carrier
abbrev StructuredCarrier := p027_l31

abbrev p027_l32 : AddGroup ℝ := inferInstance
abbrev AdditiveReals := p027_l32

abbrev p027_l33 : Group {x : ℝ // 0 < x} := inferInstance
abbrev MultiplicativePositiveReals := p027_l33

abbrev p027_l34 : AddGroup ℤ := inferInstance
abbrev AdditiveIntegers := p027_l34

theorem p027_l39 (property : (X : Type) → Group X → Prop)
    (universal : ∀ (X : Type) (group : Group X), property X group) :
    property (Multiplicative ℝ) inferInstance ∧
    property {x : ℝ // 0 < x} p027_l33 ∧
    property (Multiplicative ℤ) inferInstance :=
  ⟨universal _ _, universal _ _, universal _ _⟩
abbrev GroupLawsSpecialize := p027_l39

abbrev p027_l45 : Ring ℝ := inferInstance
abbrev RealRing := p027_l45
abbrev p027_l47 : LinearOrder ℝ := inferInstance
abbrev RealOrder := p027_l47
abbrev p027_l47_lattice : Lattice ℝ := inferInstance
abbrev RealLattice := p027_l47_lattice

theorem p027_l49 : Nonempty (Ring ℤ) ∧ Nonempty (LinearOrder ℤ) ∧ Nonempty (Lattice ℤ) ∧
    ¬Nonempty (ℤ ≃ ℝ) := by
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  rintro ⟨correspondence⟩
  exact not_countable correspondence.surjective.countable
abbrev OtherRingOrderAndLattice := p027_l49

theorem p027_l50 : ∃ X : Type, Finite X ∧ Nontrivial X ∧ Nonempty (Group X) :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, ⟨inferInstance⟩⟩
abbrev NontrivialFiniteGroup := p027_l50

abbrev p028_l07 : TopologicalSpace ℝ := inferInstance
abbrev UsualRealTopology := p028_l07

end Wilansky.TopologyForAnalysis.Chapter01
