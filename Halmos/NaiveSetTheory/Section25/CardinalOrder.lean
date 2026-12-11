import Halmos.NaiveSetTheory.Section25.CountingFamilies

namespace Halmos.NaiveSetTheory.Section25
open Set Function
open scoped Cardinal
universe u

theorem theorem_P109L016 (a b : Cardinal.{u}) :
    (a<b ∧ a≠b ∧ ¬ b<a) ∨ (a=b ∧ ¬ a<b ∧ ¬ b<a) ∨ (b<a ∧ a≠b ∧ ¬ a<b) := by
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inl ⟨h,h.ne,not_lt_of_ge h.le⟩
  · subst b
    exact Or.inr (Or.inl ⟨rfl,lt_irrefl _,lt_irrefl _⟩)
  · exact Or.inr (Or.inr ⟨h,h.ne.symm,not_lt_of_ge h.le⟩)
abbrev CardinalTrichotomy := theorem_P109L016

theorem theorem_P109L017 (C : Set Cardinal.{u}) : IsWellOrder C ((· < ·) : C → C → Prop) := inferInstance
abbrev SetOfCardinalsWellOrdered := theorem_P109L017

theorem theorem_P109L018 {ι : Type u} (C : ι → Cardinal.{u}) :
    Ordinal.IsInitial (⨆ i, (C i).ord) ∧
    (⨆ i, (C i).ord).card = ⨆ i, C i ∧
    (∀ i, C i ≤ ⨆ j, C j) ∧
    (∀ a : Cardinal.{u}, (∀ i, C i≤a) → (⨆ i, C i)≤a) ∧
    (∀ o : Ordinal.{u}, o < (⨆ i, (C i).ord) ↔ ∃ i, o < (C i).ord) := by
  refine ⟨?_,?_,fun i => le_ciSup Cardinal.bddAbove_of_small i,fun _ h => ciSup_le' h,
    fun _ => Ordinal.lt_iSup_iff⟩
  · rw [← Ordinal.iSup_ord]
    exact Ordinal.isInitial_ord _
  · rw [← Ordinal.iSup_ord,Cardinal.card_ord]
abbrev SetOfCardinalsHasCardinalSupremum := @theorem_P109L018

theorem theorem_P109L019 {ι : Type u} (C : ι → Cardinal.{u}) :
    ∀ i, C i < 2^(⨆ j, C j) :=
  fun i => (le_ciSup Cardinal.bddAbove_of_small i).trans_lt (Cardinal.cantor _)
abbrev SetOfCardinalsHasStrictCardinalBound := @theorem_P109L019

theorem prose_candidate_P109L021 (a : Cardinal.{u}) : ∃ b : Cardinal.{u}, a<b := ⟨2^a,Cardinal.cantor a⟩
abbrev NoLargestCardinal := prose_candidate_P109L021

theorem theorem_P109L021O02 : ¬ ∃ C : ZFSet.{u}, ∀ x : ZFSet.{u},
    x ∈ C ↔ ∃ a : Ordinal.{u}, Ordinal.IsInitial a ∧ x=a.toZFSet := by
  rintro ⟨C,hC⟩
  apply Ordinal.not_bddAbove_isInitial
  refine ⟨C.rank,?_⟩
  intro a ha
  have hm := (hC a.toZFSet).mpr ⟨a,ha,rfl⟩
  have hr := ZFSet.rank_lt_of_mem hm
  rw [Ordinal.rank_toZFSet] at hr
  exact hr.le
abbrev NoSetOfAllCardinals := theorem_P109L021O02

theorem theorem_P109L027 :
    (Cardinal.aleph0 : Cardinal.{u})+Cardinal.aleph0=Cardinal.aleph0 ∧
    (Ordinal.omega0 : Ordinal.{u}) < Ordinal.omega0+Ordinal.omega0 :=
  ⟨Cardinal.add_eq_self le_rfl,lt_add_of_pos_right _ Ordinal.omega0_pos⟩
abbrev CardinalSumDiffersFromOrdinalSum := theorem_P109L027

theorem exercise_P109L031 (a b : Ordinal.{u}) : (a+b).card=a.card+b.card := Ordinal.card_add a b
abbrev CardinalityOfOrdinalSum := exercise_P109L031
theorem exercise_P109L032 (a b : Ordinal.{u}) : (a*b).card=a.card*b.card := Ordinal.card_mul a b
abbrev CardinalityOfOrdinalProduct := exercise_P109L032

theorem theorem_P109L034 :
    Ordinal.IsInitial (Ordinal.omega0 : Ordinal.{u}) ∧
    (∀ a : Ordinal.{u}, a<Ordinal.omega0 ↔ ∃ n : ℕ, a=n) ∧
    (∀ X : Type u, Infinite X ↔ Cardinal.aleph0≤#X) :=
  ⟨Ordinal.isInitial_omega0,fun _ => Ordinal.lt_omega0,fun _ => Cardinal.infinite_iff⟩
abbrev OmegaIsLeastInfiniteCardinal := theorem_P109L034

noncomputable abbrev notation_P109L035 : Cardinal.{u} := Cardinal.aleph0
noncomputable abbrev AlephZero := notation_P109L035

end Halmos.NaiveSetTheory.Section25
