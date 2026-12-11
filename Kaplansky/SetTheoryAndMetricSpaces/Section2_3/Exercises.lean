import Kaplansky.SetTheoryAndMetricSpaces.Section2_3.ConcreteCycles

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_3
open Set Function Equiv
universe u v

theorem exercise_2 {α : Type u} [Lattice α]
    (h : ∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) : ∃! m : α, IsMax m := by
  obtain ⟨m, hm⟩ := zorn_le h
  have ht : IsTop m := fun y => le_sup_right.trans (hm le_sup_left)
  exact ⟨m, hm, fun y hy => le_antisymm (ht y) (hy (ht y))⟩
abbrev LatticeHasUniqueMaximalElement := @exercise_2

theorem exercise_3 {α : Type u} {β : Type v} (f : α → β) (g : β → α) :
    Monotone (fun S : Set α => (g '' (f '' S)ᶜ)ᶜ) ∧
    (Injective f → Injective g → ∃ S : Set α,
      (g '' (f '' S)ᶜ)ᶜ = S ∧ ∃ h : α → β, Bijective h ∧
      (∀ a ∈ S, h a = f a) ∧ (∀ a ∉ S, g (h a) = a)) := by
  classical
  have hmono : Monotone (fun S : Set α => (g '' (f '' S)ᶜ)ᶜ) := by
    intro S T hST
    exact compl_subset_compl.mpr (image_mono (compl_subset_compl.mpr (image_mono hST)))
  refine ⟨hmono, fun hf hg => ?_⟩
  rcases isEmpty_or_nonempty β with hβ | hβ
  · haveI : IsEmpty α := Function.isEmpty f
    refine ⟨∅, by ext a; exact isEmptyElim a, f, ?_, ?_, ?_⟩
    · exact ⟨hf, fun b => isEmptyElim b⟩
    · intro a; exact isEmptyElim a
    · intro a; exact isEmptyElim a
  let F : Set α →o Set α := ⟨_, hmono⟩
  let S := F.lfp
  have hs : (g '' (f '' S)ᶜ)ᶜ = S := F.map_lfp
  have hns : g '' (f '' S)ᶜ = Sᶜ := compl_injective (by simp [hs])
  let g' := invFun g
  have hleft : LeftInverse g' g := leftInverse_invFun hg
  have hg' : g' '' Sᶜ = (f '' S)ᶜ := by rw [← hns, hleft.image_image]
  let h : α → β := S.piecewise f g'
  have hsurj : Surjective h := by
    rw [← Set.range_eq_univ, range_piecewise, hg', union_compl_self]
  have hinj : Injective h := by
    refine (injective_piecewise_iff _).mpr ⟨hf.injOn, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨x', _, rfl⟩ : x ∈ g '' (f '' S)ᶜ := by rwa [hns]
      obtain ⟨y', _, rfl⟩ : y ∈ g '' (f '' S)ᶜ := by rwa [hns]
      rw [hleft _, hleft _] at hxy
      rw [hxy]
    · intro x hx y hy hxy
      obtain ⟨y', hy', rfl⟩ : y ∈ g '' (f '' S)ᶜ := by rwa [hns]
      rw [hleft _] at hxy
      exact hy' ⟨x, hx, hxy⟩
  refine ⟨S, hs, h, ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro a ha; exact piecewise_eq_of_mem S f g' ha
  · intro a ha
    change g (S.piecewise f g' a) = a
    rw [piecewise_eq_of_notMem S f g' ha]
    obtain ⟨b, _, hb⟩ : a ∈ g '' (f '' S)ᶜ := by rwa [hns]
    rw [← hb, hleft b]
abbrev FixedPointSchroederBernstein := @exercise_3

theorem exercise_4 {α : Type u} [PartialOrder α] :
    ∃ S : Set α, IsMaxAntichain (· ≤ ·) S := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set α | IsAntichain (· ≤ ·) S} (by
    intro C hC hchain
    refine ⟨⋃₀ C, ?_, fun T hT => subset_sUnion_of_mem hT⟩
    intro a ha b hb hne hab
    obtain ⟨A, hA, ha⟩ := ha
    obtain ⟨B, hB, hb⟩ := hb
    rcases hchain.total hA hB with h | h
    · exact hC hB (h ha) hb hne hab
    · exact hC hA ha (h hb) hne hab)
  exact ⟨S, hS.prop, fun _ hT hST => hS.eq_of_subset hT hST⟩
abbrev MaximalAntichainExists := @exercise_4

theorem exercise_5 {α : Type u} [PartialOrder α] :
    ∃ r : α → α → Prop, IsLinearOrder α r ∧ (∀ a b : α, a ≤ b → r a b) :=
  extend_partialOrder (· ≤ ·)
abbrev PartialOrderExtendsToLinearOrder := @exercise_5

theorem exercise_6 {α : Type u} [Lattice α]
    (h : ∀ C : Set α, IsChain (· ≤ ·) C →
      (∃ u, IsLUB C u) ∧ (∃ l, IsGLB C l)) :
    ∀ S : Set α, (∃ u, IsLUB S u) ∧ (∃ l, IsGLB S l) := by
  have completeFromGLB {β : Type u} [Lattice β]
      (hc : ∀ C : Set β, IsChain (· ≤ ·) C → ∃ l, IsGLB C l)
      (S : Set β) : ∃ u, IsLUB S u := by
    obtain ⟨m, hm⟩ := zorn_le (α := OrderDual (upperBounds S)) (by
      intro C hC
      have hc' : IsChain (· ≤ ·) (Subtype.val '' C : Set β) := by
        rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩ _
        rcases hC.total hx hy with hxy | hyx
        · exact Or.inr hxy
        · exact Or.inl hyx
      obtain ⟨l, hl⟩ := hc (Subtype.val '' C) hc'
      have hls : l ∈ upperBounds S := by
        intro s hs
        exact hl.2 (fun y ⟨z, _, hz⟩ => hz ▸ z.property hs)
      refine ⟨⟨l, hls⟩, ?_⟩
      intro z hz
      exact hl.1 ⟨z, hz, rfl⟩)
    refine ⟨m.val, m.property, ?_⟩
    intro y hy
    let z : upperBounds S := ⟨m.val ⊓ y, fun s hs => le_inf (m.property hs) (hy hs)⟩
    exact (show m.val ≤ z.val from hm (show z ≤ m from inf_le_left)).trans inf_le_right
  intro S
  refine ⟨completeFromGLB (fun C hC => (h C hC).2) S, ?_⟩
  apply completeFromGLB (β := OrderDual α) (S := S)
  intro C hC
  apply (h C ?_).1
  intro a ha b hb hne
  exact (hC ha hb hne).symm
abbrev ChainCompleteLatticeIsComplete := @exercise_6

end Kaplansky.SetTheoryAndMetricSpaces.Section2_3
