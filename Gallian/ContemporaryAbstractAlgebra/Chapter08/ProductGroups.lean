import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter08
variable {G H : Type*} [Group G] [Group H]

abbrev p170_l14 {ι : Type*} (F : ι → Type*) := ∀ i, F i
abbrev ExternalProduct := @p170_l14

theorem theorem_8_1 {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Group (F i)]
    [∀ i, Finite (F i)] (x : ∀ i, F i) :
    orderOf x = Finset.univ.lcm (fun i => orderOf (x i)) := Pi.orderOf x
abbrev ProductElementOrder := @theorem_8_1

theorem theorem_8_2 [Finite G] [Finite H] [IsCyclic G] [IsCyclic H] :
    IsCyclic (G × H) ↔ (Nat.card G).Coprime (Nat.card H) :=
  ⟨fun h => (Group.isCyclic_prod_iff.mp h).2.2,
    fun h => Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, h⟩⟩
abbrev CyclicProductCriterion := @theorem_8_2

theorem p174_l30 {s t : ℕ} (h : Nat.Coprime s t) :
    Nonempty (ZMod (s * t) ≃+* ZMod s × ZMod t) := ⟨ZMod.chineseRemainder h⟩
abbrev CoprimeResidueRingProduct := @p174_l30

theorem exercise_8_1 {ι : Type*} [Finite ι] (F : ι → Type*) [∀ i, Group (F i)] :
    Nonempty (Group (∀ i, F i)) := ⟨inferInstance⟩
abbrev ComponentwiseGroup := @exercise_8_1

theorem exercise_8_5 : ¬ IsAddCyclic (ℤ × ℤ) := by
  intro h
  have hc := (AddGroup.isAddCyclic_prod_iff.mp h).2.2
  simp [Nat.Coprime] at hc
abbrev IntegerSquareNotCyclic := @exercise_8_5

theorem exercise_8_15 (h : IsCyclic (G × H)) : IsCyclic G ∧ IsCyclic H :=
  ⟨(Group.isCyclic_prod_iff.mp h).1, (Group.isCyclic_prod_iff.mp h).2.1⟩
abbrev CyclicFactors := @exercise_8_15

theorem exercise_8_46 : Nonempty (ZMod 12 ≃+ ZMod 4 × ZMod 3) :=
  ⟨(ZMod.chineseRemainder (show Nat.Coprime 4 3 by decide)).toAddEquiv⟩
abbrev SplitTwelve := @exercise_8_46

theorem supplement_8_2 : (Subgroup.center G).Characteristic := inferInstance
abbrev CenterCharacteristic := @supplement_8_2

end Gallian.ContemporaryAbstractAlgebra.Chapter08
