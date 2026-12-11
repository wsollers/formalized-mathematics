import Kaplansky.SetTheoryAndMetricSpaces.Section3_3.Principles
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_3
open Set Function
universe u v

theorem exercise_1 {α β : Type u} {f : α → β} (hf : Surjective f) :
    Cardinal.mk β ≤ Cardinal.mk α := Cardinal.mk_le_of_surjective hf
abbrev SurjectionCardinalBound := @exercise_1

theorem exercise_2 (α : Type u) [Infinite α] :
    Cardinal.mk (Finset α) = Cardinal.mk α := Cardinal.mk_finset_of_infinite α
abbrev FiniteSubsetsOfInfiniteSet := exercise_2

theorem exercise_3 {α : Type u} [PartialOrder α] {C : Set α}
    (hC : IsChain (· ≤ ·) C) : ∃ M, IsMaxChain (· ≤ ·) M ∧ C ⊆ M :=
  hC.exists_maxChain
abbrev ExtendChainToMaximal := @exercise_3

theorem exercise_4 {α : Type u} [PartialOrder α]
    (h : ¬ IsChain (· ≤ ·) (univ : Set α)) :
    ∃ C D : Set α, IsMaxChain (· ≤ ·) C ∧ IsMaxChain (· ≤ ·) D ∧ C ≠ D := by
  classical
  by_contra hn
  apply h
  intro a _ b _ hab
  obtain ⟨C, hC, ha⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := a)).exists_maxChain
  obtain ⟨D, hD, hb⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := b)).exists_maxChain
  have he : C = D := by
    by_contra he
    exact hn ⟨C, D, hC, hD, he⟩
  exact hC.1 (ha (by simp)) (he ▸ hb (by simp)) hab
abbrev IncomparablePointsGiveTwoMaximalChains := @exercise_4

theorem exercise_5 {α : Type u} (f : α → α) : ∃ g, f ∘ g ∘ f = f := by
  cases isEmpty_or_nonempty α with
  | inl h => exact ⟨id, funext fun x => isEmptyElim x⟩
  | inr h =>
    letI := h
    exact ⟨invFun f, funext fun x => invFun_eq ⟨x, rfl⟩⟩
abbrev InnerInverseExists := @exercise_5

theorem exercise_6
    (h : ∀ (X : Type u) (f : X → X), ∃ g, f ∘ g ∘ f = f)
    (α : Type u) : ∃ c : {S : Set α // S.Nonempty} → α, ∀ S, c S ∈ S.val := by
  let I := {S : Set α // S.Nonempty}
  let E := Σ S : I, S.val
  let X := I ⊕ (E ⊕ PUnit)
  let f : X → X := fun x => match x with
    | .inl _ => .inr (.inr PUnit.unit)
    | .inr (.inl e) => .inl e.1
    | .inr (.inr _) => .inr (.inr PUnit.unit)
  obtain ⟨g, hg⟩ := h X f
  have hi (i : I) : f (g (.inl i)) = .inl i := by
    obtain ⟨x, hx⟩ := i.property
    exact congrFun hg (.inr (.inl ⟨i, ⟨x, hx⟩⟩))
  have hs (i : I) : {x : α // x ∈ i.val} := by
    have hh := hi i
    cases he : g (.inl i) with
    | inl j => simp [he, f] at hh
    | inr e =>
      cases e with
      | inl e =>
        rw [he] at hh
        change (Sum.inl e.1 : X) = Sum.inl i at hh
        have eqi : e.1 = i := Sum.inl.inj hh
        exact ⟨e.2.val, eqi ▸ e.2.property⟩
      | inr z => simp [he, f] at hh
  exact ⟨fun i => (hs i).val, fun i => (hs i).property⟩
abbrev InnerInverseImpliesChoice := exercise_6

end Kaplansky.SetTheoryAndMetricSpaces.Section3_3

