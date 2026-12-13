import Mathlib.Data.Int.Interval
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.WellFounded

/-! ## §1.8 — Well-ordering and induction starting at one -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

theorem theorem_1_12 (S : Set ℕ+) (hS : S.Nonempty) : ∃ n, IsLeast S n := by
  exact ⟨wellFounded_lt.min S hS, wellFounded_lt.min_mem S hS,
    fun _ hn => wellFounded_lt.min_le hn⟩

abbrev PositiveIntegerWellOrdering := theorem_1_12

/-- A least counterexample can be neither one nor a successor. In the reverse
direction, a set without a minimum would have every positive integer as a lower bound. -/
theorem p040_l31 :
    (∀ S : Set ℕ+, S.Nonempty → ∃ n, IsLeast S n) ↔
    (∀ S : Set ℕ+, 1 ∈ S → (∀ n ∈ S, n + 1 ∈ S) → S = Set.univ) := by
  constructor
  · intro hw S h1 hs
    apply Set.eq_univ_of_forall
    intro n
    by_contra hn
    obtain ⟨m, hm⟩ := hw Sᶜ ⟨n, hn⟩
    have hm1 : m ≠ 1 := fun heq => hm.1 (heq.symm ▸ h1)
    obtain ⟨j, rfl⟩ := PNat.exists_eq_succ_of_ne_one hm1
    have hjS : j ∈ S := by
      by_contra hnot
      exact (lt_irrefl j) (PNat.add_one_le_iff.mp (hm.2 hnot))
    exact hm.1 (hs j hjS)
  · intro hi S hS
    by_contra h
    have h1 : (1 : ℕ+) ∈ lowerBounds S := fun m _ => m.one_le
    have hstep : ∀ n ∈ lowerBounds S, n + 1 ∈ lowerBounds S := by
      intro n hn m hm
      apply PNat.add_one_le_iff.mpr
      refine (hn hm).lt_of_ne ?_
      intro heq
      exact h ⟨m, hm, heq ▸ hn⟩
    obtain ⟨m, hm⟩ := hS
    have hm' := Set.eq_univ_iff_forall.mp (hi _ h1 hstep) (m + 1)
    exact (lt_irrefl m) (PNat.add_one_le_iff.mp (hm' hm))

abbrev WellOrderingIffInduction := p040_l31

theorem theorem_1_13 (S : Set ℕ+) (h1 : 1 ∈ S) (hs : ∀ n ∈ S, n + 1 ∈ S) :
    S = Set.univ := by
  exact p040_l31.mp theorem_1_12 S h1 hs

abbrev PositiveIntegerInduction := theorem_1_13

theorem exercise_1_8_1 (S : Set ℕ+) (hS : S.Nonempty) (hb : BddAbove S) :
    ∃ n, IsGreatest S n := by
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image S id (Set.finite_iff_bddAbove.mpr hb) hS
  exact ⟨n, hn, fun m hm => hmax m hm⟩

abbrev BoundedPositiveIntegersHaveMaximum := exercise_1_8_1

theorem exercise_1_8_2 (S : Set ℤ) (hS : S.Nonempty) (hl : BddBelow S) (hu : BddAbove S) :
    (∃ m, IsGreatest S m) ∧ (∃ n, IsLeast S n) := by
  have hf := hl.finite_of_bddAbove hu
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image S id hf hS
  obtain ⟨n, hn, hmin⟩ := Set.exists_min_image S id hf hS
  exact ⟨⟨m, hm, fun k hk => hmax k hk⟩, ⟨n, hn, fun k hk => hmin k hk⟩⟩

abbrev BoundedIntegersHaveExtrema := exercise_1_8_2

/-- The pointer to Appendix A.8 refers to induction as a proof method. -/
abbrev exercise_1_8_3 := @PNat.recOn

abbrev InductionForAppendixExercises := @exercise_1_8_3

end Bruckner.ElementaryRealAnalysis.Chapter01
