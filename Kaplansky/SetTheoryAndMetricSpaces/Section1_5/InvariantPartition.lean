import Kaplansky.SetTheoryAndMetricSpaces.Section1_5.Relations
import Mathlib.Data.Setoid.Basic

noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_5
universe u
variable {α : Type u}
open Set

theorem exercise_5 (f : α → α) :
    ∃! P : Set (Set α), Setoid.IsPartition P ∧ ∀ S ∈ P, indecomposable f S := by
  classical
  let s := Relation.EqvGen.setoid (fun x y : α => f x = y)
  have edge (x : α) : s x (f x) := Relation.EqvGen.rel _ _ rfl
  have back (x a : α) : s (f x) a ↔ s x a :=
    ⟨fun h => s.trans' (edge x) h, fun h => s.trans' (s.symm' (edge x)) h⟩
  have hinv (a : α) : invariant f {x | s x a} := fun x hx => (back x a).mpr hx
  have hind (a : α) : indecomposable f {x | s x a} := by
    refine ⟨hinv a, ?_⟩
    intro B C hB hC hd hu
    have hpres (x : α) : x ∈ B ↔ f x ∈ B := by
      refine ⟨fun hx => hB hx, ?_⟩
      intro hx
      have hfx : s (f x) a := hu.le (Or.inl hx)
      have hxclass := (back x a).mp hfx
      have hxunion : x ∈ B ∪ C := hu.symm ▸ hxclass
      rcases hxunion with hxB | hxC
      · exact hxB
      · exact False.elim (Set.disjoint_left.mp hd hx (hC hxC))
    have hker : s ≤ Setoid.ker (fun x => x ∈ B) := by
      apply Setoid.eqvGen_le
      intro x y hxy
      subst y
      exact propext (hpres x)
    by_cases ha : a ∈ B
    · right
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hxC
      have hxclass : s x a := hu.le (Or.inr hxC)
      have hxB : x ∈ B := (hker hxclass).mpr ha
      exact Set.disjoint_left.mp hd hxB hxC
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hxB
      have hxclass : s x a := hu.le (Or.inl hxB)
      exact ha ((hker hxclass).mp hxB)
  refine ⟨s.classes, ⟨s.isPartition_classes, ?_⟩, ?_⟩
  · rintro S ⟨a, rfl⟩
    exact hind a
  · intro P hP
    have hrel : s ≤ Setoid.mkClasses P hP.1.2 := by
      apply Setoid.eqvGen_le
      intro x y hxy
      subst y
      intro S hS hx
      exact (hP.2 S hS).1 hx
    have hclass (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) :
        S = {x | s x a} := by
      have hsub : {x | s x a} ⊆ S := by
        intro x hx
        exact hrel (s.symm' hx) S hS ha
      have hsplit : invariant f (S \ {x | s x a}) := by
        intro x hx
        exact ⟨(hP.2 S hS).1 hx.1, fun h => hx.2 ((back x a).mp h)⟩
      have hu : {x | s x a} ∪ (S \ {x | s x a}) = S := by
        ext x
        simp only [mem_union, mem_setOf_eq, mem_sdiff]
        tauto
      have hd : Disjoint {x | s x a} (S \ {x | s x a}) := by
        exact disjoint_left.mpr (fun x hx hy => hy.2 hx)
      rcases (hP.2 S hS).2 _ _ (hinv a) hsplit hd hu with he | he
      · have haa : a ∈ ({x | s x a} : Set α) := s.refl' a
        rw [he] at haa
        exact False.elim haa
      · rw [he, union_empty] at hu
        exact hu.symm
    apply Set.Subset.antisymm
    · intro S hS
      obtain ⟨a, ha⟩ := Setoid.nonempty_of_mem_partition hP.1 hS
      exact ⟨a, hclass S hS a ha⟩
    · rintro S ⟨a, rfl⟩
      obtain ⟨T, ⟨hT, ha⟩, _⟩ := hP.1.2 a
      rwa [← hclass T hT a ha]
abbrev UniqueIndecomposableInvariantPartition := @exercise_5
end Kaplansky.SetTheoryAndMetricSpaces.Section1_5
