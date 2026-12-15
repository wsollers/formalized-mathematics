import Tao.Analysis1.Chapter03.Fundamentals

/-! §3.1. Partial functional relations, images and infinity. -/

namespace Tao.Analysis1.Chapter03

variable {α β : Type*}

theorem axiom_3_6 (A : Set α) (P : α → β → Prop)
    (_h : ∀ x ∈ A, ∀ y z, P x y → P x z → y = z) :
    ∃ B : Set β, ∀ z, z ∈ B ↔ ∃ x ∈ A, P x z :=
  ⟨{z | ∃ x ∈ A, P x z}, fun _ => Iff.rfl⟩

abbrev PartialReplacement := @axiom_3_6

theorem axiom_3_6_pure (A : ZFSet.{0}) (P : ZFSet.{0} → ZFSet.{0} → Prop)
    (h : ∀ x ∈ A, ∀ y z, P x y → P x z → y = z) :
    ∃ B : ZFSet.{0}, ∀ z, z ∈ B ↔ ∃ x ∈ A, P x z := by
  let D := {x : A // ∃ y, P x.val y}
  let f : D → ZFSet.{0} := fun i => Classical.choose i.property
  refine ⟨ZFSet.range f, fun z => ZFSet.mem_range.trans ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val.val, i.val.property, Classical.choose_spec i.property⟩
  · rintro ⟨x, hx, hz⟩
    let i : D := ⟨⟨x, hx⟩, z, hz⟩
    exact ⟨i, h x hx _ z (Classical.choose_spec i.property) hz⟩

abbrev SmallRangeReplacement := axiom_3_6_pure

theorem exercise_3_1_11 (A : Set α) (P : α → Prop) :
    ∃ B : Set α, ∀ y, y ∈ B ↔ y ∈ A ∧ P y := by
  obtain ⟨B, h⟩ := axiom_3_6 A (fun x y => P x ∧ x = y)
    (fun _ _ _ _ p q => p.2.symm.trans q.2)
  refine ⟨B, fun y => (h y).trans ?_⟩
  exact ⟨by rintro ⟨x, hx, px, rfl⟩; exact ⟨hx, px⟩, fun k => ⟨y, k.1, k.2, rfl⟩⟩

abbrev SeparationFromReplacement := @exercise_3_1_11

theorem p061_l15 (A : Set α) (f : α → β) :
    {y | ∃ x ∈ A, y = f x} = f '' A := by
  ext y; simp only [Set.mem_setOf_eq, Set.mem_image, eq_comm]

abbrev FunctionalReplacementIsImage := @p061_l15

theorem example_3_1_31 : (∀ x ∈ ({3,5,9} : Set ℕ), ∃! y, y = x.succ) ∧
    Nat.succ '' ({3,5,9} : Set ℕ) = {4,6,10} := by
  refine ⟨fun x _ => ⟨x.succ, rfl, fun _ h => h⟩, ?_⟩
  simp only [Set.image_insert_eq, Set.image_singleton] <;> rfl

abbrev ReplaceBySuccessors := example_3_1_31

theorem example_3_1_32 :
    (∀ _x ∈ ({3,5,9} : Set ℕ), ∃! y : ℕ, y = 1) ∧
    (fun _ : ℕ => 1 : ℕ → ℕ) '' {3,5,9} = {1} ∧
    ({1} : Set ℕ).ncard < ({3,5,9} : Set ℕ).ncard := by
  refine ⟨fun _ _ => ⟨1, rfl, fun _ h => h⟩, ?_, by simp [Set.ncard_insert_of_notMem]⟩
  exact (show ({3,5,9} : Set ℕ).Nonempty from ⟨3, by simp⟩).image_const 1

abbrev ConstantImageShrinks := example_3_1_32

theorem p061_l19 (A : Set α) (P : α → Prop) (f : α → β) (y : β) :
    y ∈ f '' {x ∈ A | P x} ↔ ∃ x ∈ A, P x ∧ f x = y := by
  simp only [Set.mem_image, Set.mem_setOf_eq, and_assoc]

abbrev FilterThenMap := @p061_l19

theorem p061_l24 : Nat.succ '' {n ∈ ({3,5,9} : Set ℕ) | n < 6} = {4,6} := by
  have h : {n ∈ ({3,5,9} : Set ℕ) | n < 6} = {3,5} := by ext; simp <;> omega
  rw [h, Set.image_insert_eq, Set.image_singleton]
  <;> rfl

abbrev FilteredSuccessors := p061_l24

theorem axiom_3_7 :
    ∃ N : Set ℕ, N.Infinite ∧ ∃ (z : N) (s : N → N), Chapter02.p038_l04 z s := by
  let e : ℕ ≃ (Set.univ : Set ℕ) :=
    ⟨fun n => ⟨n, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  exact ⟨Set.univ, Set.infinite_univ, _, _, Chapter02.remark_2_1_14 e⟩

abbrev InfinitePeanoSet := axiom_3_7

theorem p061_l36 : 3 ∈ (Set.univ : Set ℕ) ∧ 5 ∈ (Set.univ : Set ℕ) ∧
    7 ∈ (Set.univ : Set ℕ) ∧ ({3,5,9} : Set ℕ) = {3} ∪ {5,9} := by
  simp
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

abbrev NaturalObjectsAndTheirTriple := p061_l36

theorem example_3_1_33 :
    (fun n : ℕ => n + 3) '' Set.Icc 0 5 = (fun m : ℕ => 8 - m) '' Set.Icc 0 5 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨n, ⟨_, hn⟩, rfl⟩
    exact ⟨5 - n, ⟨Nat.zero_le _, by omega⟩, by dsimp only; omega⟩
  · rintro _ ⟨m, ⟨_, hm⟩, rfl⟩
    exact ⟨5 - m, ⟨Nat.zero_le _, by omega⟩, by dsimp only; omega⟩

abbrev EqualImagesByReversal := example_3_1_33

theorem example_3_1_33_pointwise (n : ℕ) : n + 3 ≠ 8 - n ∧
    (n : ℤ) + 3 ≠ 8 - (n : ℤ) := by omega

abbrev NeverEqualAtSameIndex := example_3_1_33_pointwise

theorem example_3_1_33_rename :
    (fun n : ℕ => 8 - n) '' Set.Icc 0 5 = (fun m : ℕ => 8 - m) '' Set.Icc 0 5 := rfl

abbrev RenameBoundIndex := example_3_1_33_rename

end Tao.Analysis1.Chapter03
