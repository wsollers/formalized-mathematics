import Kaplansky.SetTheoryAndMetricSpaces.Section3_3.Lemmas
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Choose

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_3
open Set Function
universe u v

theorem choiceFunction (α : Type u) :
    ∃ f : {S : Set α // S.Nonempty} → α, ∀ S, f S ∈ S.val :=
  ⟨fun S => S.property.choose, fun S => S.property.choose_spec⟩
abbrev ChoiceFunction := choiceFunction

theorem choiceByMinimum (α : Type u) [LinearOrder α] [WellFoundedLT α] :
    ∃ f : {S : Set α // S.Nonempty} → α, ∀ S, IsLeast S.val (f S) := by
  refine ⟨fun S => wellFounded_lt.min S.val S.property, fun S => ⟨?_, ?_⟩⟩
  · exact wellFounded_lt.min_mem _ _
  · intro x hx
    exact le_of_not_gt (wellFounded_lt.not_lt_min _ hx)
abbrev ChoiceByMinimum := choiceByMinimum

theorem chainCompleteZorn {α : Type u} [PartialOrder α]
    (h : ∀ C : Set α, IsChain (· ≤ ·) C → ∃ a, IsLUB C a) : ∃ a : α, IsMax a := by
  classical
  by_contra hn
  have hh : ∀ a : α, ∃ b, a < b := fun a => not_isMax_iff.mp (fun ha => hn ⟨a, ha⟩)
  choose g hg using hh
  exact lemma_2 h ⟨g, hg⟩
abbrev ChainCompleteZorn := @chainCompleteZorn

theorem maximalChainPrinciple (α : Type u) [PartialOrder α] :
    ∃ C : Set α, IsMaxChain (· ≤ ·) C := ⟨maxChain (· ≤ ·), maxChain_spec⟩
abbrev MaximalChainPrinciple := maximalChainPrinciple

theorem maximalChainUpperBound {α : Type u} [PartialOrder α] {C : Set α}
    (hC : IsMaxChain (· ≤ ·) C) {a : α} (ha : a ∈ upperBounds C) : IsMax a := by
  intro b hab
  have he : C = insert b C := hC.2
    (hC.1.insert (fun x hx _ => Or.inr ((ha hx).trans hab))) (subset_insert _ _)
  have hb : b ∈ C := he.symm ▸ (by simp : b ∈ insert b C)
  exact ha hb
abbrev MaximalChainUpperBound := @maximalChainUpperBound

theorem upperBoundOutsideChain {α : Type u} [PartialOrder α]
    (hn : ∀ a : α, ¬ IsMax a) {C : Set α} (hC : BddAbove C) :
    ∃ a ∈ upperBounds C, a ∉ C := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := not_isMax_iff.mp (hn a)
  exact ⟨b, fun c hc => (ha hc).trans hb.le, fun h => not_lt_of_ge (ha h) hb⟩
abbrev UpperBoundOutsideChain := @upperBoundOutsideChain

theorem choiceTransversal {α : Type u} {ι : Type v} (A : ι → Set α)
    (hd : Pairwise (Disjoint on A)) (hn : ∀ i, (A i).Nonempty) :
    ∃ B : Set α, B ⊆ ⋃ i, A i ∧ ∀ i, ∃! x, x ∈ B ∧ x ∈ A i := by
  classical
  choose f hf using hn
  refine ⟨range f, ?_, fun i => ⟨f i, ⟨mem_range_self i, hf i⟩, ?_⟩⟩
  · rintro x ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i, hf i⟩
  · rintro x ⟨⟨j, rfl⟩, hx⟩
    by_cases hji : j = i
    · exact congrArg f hji
    · exact (Set.disjoint_left.mp (hd hji) (hf j) hx).elim
abbrev ChoiceTransversal := @choiceTransversal

theorem nonemptyProduct {ι : Type u} (A : ι → Type v) (hn : ∀ i, Nonempty (A i)) :
    Nonempty (∀ i, A i) := ⟨fun i => Classical.choice (hn i)⟩
abbrev NonemptyProduct := @nonemptyProduct

theorem countableChoice {ι : Type u} [_root_.Countable ι] :
    (∀ (α : Type v) (A : ι → Set α), Pairwise (Disjoint on A) →
      (∀ i, (A i).Nonempty) →
      ∃ B : Set α, B ⊆ ⋃ i, A i ∧ ∀ i, ∃! x, x ∈ B ∧ x ∈ A i) ∧
    (∀ A : ι → Type v, (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)) :=
  ⟨fun _ A => choiceTransversal A, nonemptyProduct⟩
abbrev CountableChoice := @countableChoice

theorem chainOfChainsSupremum {α : Type u} [PartialOrder α]
    (C : Set {S : Set α // IsChain (· ≤ ·) S}) (hC : IsChain (· ≤ ·) C) :
    ∃ U : {S : Set α // IsChain (· ≤ ·) S}, IsLUB C U ∧ U.val = ⋃ S ∈ C, S.val := by
  let U : Set α := ⋃ S ∈ C, S.val
  have hU : IsChain (· ≤ ·) U := by
    rintro x hx y hy hxy
    obtain ⟨S, hS, hx⟩ : ∃ S ∈ C, x ∈ S.val := by simpa [U] using hx
    obtain ⟨T, hT, hy⟩ : ∃ T ∈ C, y ∈ T.val := by simpa [U] using hy
    rcases hC.total hS hT with h | h
    · exact T.property (h hx) hy hxy
    · exact S.property hx (h hy) hxy
  refine ⟨⟨U, hU⟩, ⟨?_, ?_⟩, rfl⟩
  · intro S hS x hx
    exact mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨hS, hx⟩⟩
  · intro T hT x hx
    obtain ⟨S, hS, hx⟩ : ∃ S ∈ C, x ∈ S.val := by simpa [U] using hx
    exact hT hS hx
abbrev ChainOfChainsSupremum := @chainOfChainsSupremum

theorem choiceZornWellOrdering : List.TFAE [
    (∀ α : Type u, ∃ f : {S : Set α // S.Nonempty} → α, ∀ S, f S ∈ S.val),
    (∀ (α : Type u) [PartialOrder α],
      (∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) → ∃ a : α, IsMax a),
    (∀ α : Type u, ∃ (_ : LinearOrder α), WellFoundedLT α)] := by
  apply List.tfae_of_forall True
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact iff_true_intro choiceFunction
  · exact iff_true_intro (fun _ _ => zorn_le)
  · exact iff_true_intro exists_wellFoundedLT
abbrev ChoiceZornWellOrdering := choiceZornWellOrdering

theorem zornVariants : List.TFAE [
    (∀ (α : Type u) [PartialOrder α],
      (∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) → ∃ a : α, IsMax a),
    (∀ (α : Type u) [PartialOrder α],
      (∀ C : Set α, IsChain (· ≤ ·) C → ∃ a, IsLUB C a) → ∃ a : α, IsMax a),
    (∀ (α : Type u) [PartialOrder α], ∃ C : Set α, IsMaxChain (· ≤ ·) C)] := by
  apply List.tfae_of_forall True
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact iff_true_intro (fun _ _ => zorn_le)
  · exact iff_true_intro (fun _ _ => chainCompleteZorn)
  · exact iff_true_intro maximalChainPrinciple
abbrev ZornVariants := zornVariants

theorem choiceFormulations : List.TFAE [
    (∀ α : Type u, ∃ f : {S : Set α // S.Nonempty} → α, ∀ S, f S ∈ S.val),
    (∀ (α ι : Type u) (A : ι → Set α), Pairwise (Disjoint on A) →
      (∀ i, (A i).Nonempty) →
      ∃ B : Set α, B ⊆ ⋃ i, A i ∧ ∀ i, ∃! x, x ∈ B ∧ x ∈ A i),
    (∀ (ι : Type u) (A : ι → Type u), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i))] := by
  apply List.tfae_of_forall True
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact iff_true_intro choiceFunction
  · exact iff_true_intro (fun _ _ => choiceTransversal)
  · exact iff_true_intro (fun _ => nonemptyProduct)
abbrev ChoiceFormulations := choiceFormulations

end Kaplansky.SetTheoryAndMetricSpaces.Section3_3
