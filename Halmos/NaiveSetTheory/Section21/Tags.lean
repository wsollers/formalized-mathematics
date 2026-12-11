import Halmos.NaiveSetTheory.Section20.Counting
import Mathlib.Data.Sigma.Order

namespace Halmos.NaiveSetTheory.Section21
universe u v

theorem theorem_P089L010 {α : Type u} (E F : Set α) (hE : E.Finite) (hF : F.Finite)
    (h : Disjoint E F) : (E ∪ F).ncard = E.ncard + F.ncard := Set.ncard_union_eq h hE hF
abbrev NaturalAdditionByDisjointCardinality := @theorem_P089L010

abbrev definition_P089L026 {α : Type u} (E F : Set α) : Set (α × ℕ) × Set (α × ℕ) :=
  (E ×ˢ {0},F ×ˢ {1})
abbrev TwoTaggedCopies := @definition_P089L026

theorem theorem_P089L028 {α : Type u} (E F : Set α) :
    Disjoint (TwoTaggedCopies E F).1 (TwoTaggedCopies E F).2 := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hp0 : p.2 = 0 := hp.2
  have hp1 : p.2 = 1 := hq.2
  omega
abbrev TwoTaggedCopiesDisjoint := @theorem_P089L028

theorem TaggingBijOn {α : Type u} {ι : Type v} (E : Set α) (i : ι) :
    Set.BijOn (fun x => (x,i)) E (E ×ˢ {i}) := by
  refine ⟨fun x hx => ⟨hx,rfl⟩,fun x _ y _ h => congrArg Prod.fst h,?_⟩
  rintro ⟨x,j⟩ ⟨hx,(hj : j = i)⟩
  subst j
  exact ⟨x,hx,rfl⟩

theorem theorem_P089L030 {α : Type u} (E F : Set α) :
    Set.BijOn (fun x => (x,(0 : ℕ))) E (TwoTaggedCopies E F).1 ∧
    Set.BijOn (fun x => (x,(1 : ℕ))) F (TwoTaggedCopies E F).2 :=
  ⟨TaggingBijOn E 0,TaggingBijOn F 1⟩
abbrev TaggingBijections := @theorem_P089L030

def TaggedOrderIso {α : Type u} {ι : Type v} [PartialOrder α] [PartialOrder ι]
    (E : Set α) (i : ι) : E ≃o (E ×ˢ {i}) where
  toFun x := ⟨(x.val,i),x.property,rfl⟩
  invFun x := ⟨x.val.1,x.property.1⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl x.property.2.symm
  map_rel_iff' := by intro x y; change (x.val ≤ y.val ∧ i ≤ i) ↔ x.val ≤ y.val; simp

theorem theorem_P090L009 {α : Type u} [PartialOrder α] (E : Set α) (i : ℕ) :
    Nonempty (E ≃o (E ×ˢ {i})) ∧
    ((∀ x y : E, x ≤ y ∨ y ≤ x) →
      ∀ x y : (E ×ˢ {i}), x ≤ y ∨ y ≤ x) ∧
    (IsWellOrder E (· < ·) → IsWellOrder (E ×ˢ {i}) (· < ·)) := by
  let e := TaggedOrderIso E i
  refine ⟨⟨e⟩,?_,?_⟩
  · intro h x y
    exact (h (e.symm x) (e.symm y)).imp e.symm.le_iff_le.mp e.symm.le_iff_le.mp
  · intro h
    letI := h
    exact e.symm.toOrderEmbedding.isWellOrder
abbrev TaggingTransportsOrder := @theorem_P090L009

abbrev definition_P090L018 {α : Type u} {ι : Type v} (E : ι → Set α) (i : ι) := E i ×ˢ {i}
abbrev TaggedFamily := @definition_P090L018

theorem theorem_P090L019 {α : Type u} {ι : Type v} [PartialOrder α] [PartialOrder ι]
    (E : ι → Set α) :
    (Pairwise (fun i j => Disjoint (TaggedFamily E i) (TaggedFamily E j))) ∧
    (∀ i, Set.BijOn (fun x => (x,i)) (E i) (TaggedFamily E i)) ∧
    (∀ i, Nonempty (E i ≃o TaggedFamily E i)) := by
  refine ⟨?_,fun i => TaggingBijOn (E i) i,fun i => ⟨TaggedOrderIso (E i) i⟩⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact hij ((show p.2 = i from hp.2).symm.trans (show p.2 = j from hq.2))
abbrev TaggedFamilyPairwiseDisjoint := @theorem_P090L019

end Halmos.NaiveSetTheory.Section21
