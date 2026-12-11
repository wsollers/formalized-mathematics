import Kaplansky.SetTheoryAndMetricSpaces.Section2_3.Exercises
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_4
open Set Function Cardinal
universe u

abbrev cardinalAdd : Cardinal.{u} → Cardinal.{u} → Cardinal.{u} := (· + ·)
abbrev CardinalAddition := cardinalAdd

theorem theorem_12 (α : Type u) [Infinite α] :
    ∃ P : Set (Set α), Setoid.IsPartition P ∧
      ∀ S ∈ P, Countable S ∧ Infinite S := by
  classical
  obtain ⟨e⟩ : Nonempty (α ≃ α × ℕ) := Cardinal.eq.mp (by
    simp [Cardinal.mk_prod])
  let s := Setoid.ker (fun x : α => (e x).1)
  refine ⟨s.classes, s.isPartition_classes, ?_⟩
  rintro S ⟨a, rfl⟩
  let g : ℕ ≃ {x : α | (e x).1 = (e a).1} :=
    { toFun := fun n => ⟨e.symm ((e a).1, n), by simp⟩
      invFun := fun x => (e x.val).2
      left_inv := fun n => by simp
      right_inv := fun x => by
        apply Subtype.ext
        apply e.injective
        simp only [e.apply_symm_apply]
        exact Prod.ext x.property.symm rfl }
  exact ⟨g.symm.injective.countable, Infinite.of_injective g g.injective⟩
abbrev InfiniteSetPartitionsIntoCountablyInfiniteSets := theorem_12

theorem theorem_13 (α : Type u) [Infinite α] :
    ∃ B C : Set α, Disjoint B C ∧ B ∪ C = Set.univ ∧ #B = #α ∧ #C = #α := by
  classical
  obtain ⟨e⟩ : Nonempty ((α ⊕ α) ≃ α) := Cardinal.eq.mp (by
    simp [Cardinal.mk_sum, Cardinal.add_eq_self (Cardinal.aleph0_le_mk α)])
  let f : α → α := fun x => e (Sum.inl x)
  let g : α → α := fun x => e (Sum.inr x)
  have hf : Injective f := e.injective.comp Sum.inl_injective
  have hg : Injective g := e.injective.comp Sum.inr_injective
  refine ⟨range f, range g, ?_, ?_, (Equiv.ofInjective f hf).cardinal_eq.symm,
    (Equiv.ofInjective g hg).cardinal_eq.symm⟩
  · rw [disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl (e.injective hb)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    cases y with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩
abbrev InfiniteSetSplitsIntoTwoEquinumerousParts := theorem_13

theorem theorem_14 (d e : Cardinal.{u}) (hde : d ≤ e) (he : ℵ₀ ≤ e) :
    d + e = e := Cardinal.add_eq_right he hde
abbrev InfiniteCardinalAbsorbsSmallerSum := theorem_14

theorem disjointUnionCardinal {α : Type u} (A B : Set α) (h : Disjoint A B) :
    #(↥(A ∪ B)) = #A + #B := Cardinal.mk_union_of_disjoint h
abbrev DisjointUnionCardinal := @disjointUnionCardinal

theorem finiteCardinalAddition (m n : ℕ) :
    (m : Cardinal.{u}) + (n : Cardinal.{u}) = ((m + n : ℕ) : Cardinal.{u}) := by simp
abbrev FiniteCardinalAddition := finiteCardinalAddition

theorem disjointRepresentatives (α β : Type u) :
    Disjoint (range (Sum.inl : α → α ⊕ β)) (range (Sum.inr : β → α ⊕ β)) ∧
    #(range (Sum.inl : α → α ⊕ β)) = #α ∧
    #(range (Sum.inr : β → α ⊕ β)) = #β := by
  refine ⟨?_, (Equiv.ofInjective _ Sum.inl_injective).cardinal_eq.symm,
    (Equiv.ofInjective _ Sum.inr_injective).cardinal_eq.symm⟩
  rw [disjoint_left]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  exact Sum.inr_ne_inl hb
abbrev DisjointRepresentatives := disjointRepresentatives

theorem exercise_1 (d e : Cardinal.{u}) :
    (e < d → ¬∃ x, d + x = e) ∧
    (ℵ₀ ≤ d → ∀ x, d + x = d ↔ x ≤ d) ∧
    (d < e → ℵ₀ ≤ e → ∀ x, d + x = e ↔ x = e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h ⟨x, hx⟩
    exact h.not_ge (hx ▸ self_le_add_right d x)
  · intro hd x
    exact ⟨fun hx => hx ▸ self_le_add_left x d, Cardinal.add_eq_left hd⟩
  · intro hde he x
    exact ⟨fun hx => Cardinal.eq_of_add_eq_of_aleph0_le hx hde he,
      fun hx => by subst x; exact Cardinal.add_eq_right he hde.le⟩
abbrev CardinalSubtractionSolutions := exercise_1

/-- Uses the positive/nonpositive real half-lines, independently of Theorems 13 and 14. -/
theorem exercise_2 : (𝔠 : Cardinal.{0}) + 𝔠 = 𝔠 := by
  have h := Cardinal.mk_sum_compl (Ioi (0 : ℝ))
  simpa only [compl_Ioi, Cardinal.mk_Ioi_real, Cardinal.mk_Iic_real, Cardinal.mk_real] using h
abbrev ContinuumPlusContinuum := exercise_2

end Kaplansky.SetTheoryAndMetricSpaces.Section2_4
