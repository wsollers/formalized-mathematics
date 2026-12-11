import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Cover

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_3
open Set Function
universe u

abbrev tower {α : Type u} [ChainCompletePartialOrder α] [OrderBot α]
    (g : α → α) (A : Set α) : Prop := ChainCompletePartialOrder.IsAdmissible ⊥ g A
abbrev Tower := @tower
abbrev leastTower {α : Type u} [ChainCompletePartialOrder α] [OrderBot α]
    (g : α → α) : Set α := ChainCompletePartialOrder.bot ⊥ g
abbrev LeastTower := @leastTower

theorem lemma_1 {α : Type u} [PartialOrder α]
    (h : ∀ C : Set α, IsChain (· ≤ ·) C → ∃ a, IsLUB C a) :
    ¬ ∃ g : α → α, ∀ x, CovBy x (g x) := by
  classical
  rintro ⟨g, hg⟩
  letI : Nonempty α := ⟨(h ∅ (by simp [IsChain])).choose⟩
  letI : ChainCompletePartialOrder α := {
    toPartialOrder := inferInstance
    cSup := fun c => (h c.carrier c.isChain').choose
    le_cSup := fun c x hx => (h c.carrier c.isChain').choose_spec.1 hx
    cSup_le := fun c x hx => (h c.carrier c.isChain').choose_spec.2 hx }
  obtain ⟨a, ha⟩ := ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary
    (fun x => (hg x).le)
  exact (hg a).lt.ne ha.symm
abbrev NoEverywhereImmediateSuccessorMap := @lemma_1

theorem lemma_2 {α : Type u} [PartialOrder α]
    (h : ∀ C : Set α, IsChain (· ≤ ·) C → ∃ a, IsLUB C a) :
    ¬ ∃ g : α → α, ∀ x, x < g x := by
  classical
  rintro ⟨g, hg⟩
  letI : Nonempty α := ⟨(h ∅ (by simp [IsChain])).choose⟩
  letI : ChainCompletePartialOrder α := {
    toPartialOrder := inferInstance
    cSup := fun c => (h c.carrier c.isChain').choose
    le_cSup := fun c x hx => (h c.carrier c.isChain').choose_spec.1 hx
    cSup_le := fun c x hx => (h c.carrier c.isChain').choose_spec.2 hx }
  obtain ⟨a, ha⟩ := ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary
    (fun x => (hg x).le)
  exact (hg a).ne ha.symm
abbrev NoEverywhereStrictlyIncreasingSelfMap := @lemma_2

theorem towerCharacterization {α : Type u} [ChainCompletePartialOrder α] [OrderBot α]
    (g : α → α) (A : Set α) : tower g A ↔
    ⊥ ∈ A ∧ g '' A ⊆ A ∧
      ∀ C ⊆ A, IsChain (· ≤ ·) C → ∀ a, IsLUB C a → a ∈ A := by
  constructor
  · intro h
    refine ⟨h.base_isLeast.1, h.image_self_subset_self, ?_⟩
    intro C hC hchain a ha
    by_cases hn : C.Nonempty
    · let c : NonemptyChain α := ⟨C, hn, hchain⟩
      have hsup : IsLUB C (ChainCompletePartialOrder.cSup c) :=
        ⟨fun x hx => ChainCompletePartialOrder.le_cSup c x hx,
          fun x hx => ChainCompletePartialOrder.cSup_le c x hx⟩
      exact hsup.unique ha ▸ h.cSup_mem c hC
    · have he : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      have hab : a ≤ ⊥ := ha.2 (by simp [he, upperBounds])
      exact le_antisymm hab bot_le ▸ h.base_isLeast.1
  · rintro ⟨hbot, hg, hsup⟩
    refine ⟨⟨hbot, fun _ _ => bot_le⟩, hg, ?_⟩
    intro c hc
    exact hsup c.carrier hc c.isChain' _
      ⟨fun x hx => ChainCompletePartialOrder.le_cSup c x hx,
        fun x hx => ChainCompletePartialOrder.cSup_le c x hx⟩
abbrev TowerCharacterization := @towerCharacterization

theorem universalTower {α : Type u} [ChainCompletePartialOrder α] [OrderBot α]
    (g : α → α) : tower g Set.univ :=
  ⟨⟨mem_univ _, fun _ _ => bot_le⟩, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
abbrev UniversalTower := @universalTower

theorem leastTowerAdmissible {α : Type u} [ChainCompletePartialOrder α] [OrderBot α]
    {g : α → α} (hg : ∀ x, x ≤ g x) : tower g (leastTower g) :=
  ChainCompletePartialOrder.bot_isAdmissible hg
abbrev LeastTowerAdmissible := @leastTowerAdmissible

theorem leastTowerChain {α : Type u} [ChainCompletePartialOrder α] [OrderBot α]
    {g : α → α} (hg : ∀ x, x ≤ g x) : IsChain (· ≤ ·) (leastTower g) :=
  ChainCompletePartialOrder.IsExtremePt.bot_isChain hg
abbrev LeastTowerChain := @leastTowerChain

end Kaplansky.SetTheoryAndMetricSpaces.Section3_3
