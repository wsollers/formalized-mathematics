import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Order.Bounds.Basic

/-! Problem 1.11.4: constructing the positive naturals inside the reals.
The identification with shifted natural casts comes after induction and well-ordering. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open Set

def p048_l23 (S : Set ℝ) : Prop := 1 ∈ S ∧ ∀ x ∈ S, x + 1 ∈ S

abbrev RealInductiveSet := p048_l23

theorem exercise_1_11_4_a : RealInductiveSet univ := by
  exact ⟨mem_univ _, fun _ _ => mem_univ _⟩

abbrev AllRealsInductive := exercise_1_11_4_a

theorem exercise_1_11_4_b :
    IsLeast {S : Set ℝ | RealInductiveSet S} (⋂₀ {S : Set ℝ | RealInductiveSet S}) := by
  constructor
  · constructor
    · exact mem_sInter.mpr fun S hS => (show RealInductiveSet S from hS).1
    · intro x hx
      exact mem_sInter.mpr fun S hS =>
        (show RealInductiveSet S from hS).2 x (mem_sInter.mp hx S hS)
  · intro S hS
    exact sInter_subset_of_mem hS

abbrev IntersectionLeastInductiveSet := exercise_1_11_4_b

def exercise_1_11_4_c : Set ℝ := ⋂₀ {S : Set ℝ | RealInductiveSet S}

abbrev InductiveNaturals := exercise_1_11_4_c

private theorem naturalsInductive : RealInductiveSet InductiveNaturals := by
  exact exercise_1_11_4_b.1

theorem exercise_1_11_4_d (S : Set ℝ) (hS : S ⊆ InductiveNaturals) (h1 : 1 ∈ S)
    (hs : ∀ x ∈ InductiveNaturals, x ∈ S → x + 1 ∈ S) :
    RealInductiveSet S ∧ S = InductiveNaturals := by
  have hi : RealInductiveSet S := ⟨h1, fun x hx => hs x (hS hx) hx⟩
  exact ⟨hi, Set.Subset.antisymm hS (exercise_1_11_4_b.2 hi)⟩

abbrev InductionByLeastInductiveSet := exercise_1_11_4_d

private theorem inductiveNaturalsInduction (P : ℝ → Prop) (h1 : P 1)
    (hs : ∀ x ∈ InductiveNaturals, P x → P (x + 1)) :
    ∀ x ∈ InductiveNaturals, P x := by
  have heq := (exercise_1_11_4_d {x | x ∈ InductiveNaturals ∧ P x}
    (fun _ hx => hx.1) ⟨naturalsInductive.1, h1⟩
    (fun x hx hp => ⟨naturalsInductive.2 x hx, hs x hx hp.2⟩)).2
  intro x hx
  have h : x ∈ {y | y ∈ InductiveNaturals ∧ P y} := by rw [heq]; exact hx
  exact h.2

private theorem inductiveNaturalsOneLe : ∀ x ∈ InductiveNaturals, 1 ≤ x := by
  apply inductiveNaturalsInduction (fun x => 1 ≤ x) le_rfl
  intro x _ hx
  exact hx.trans (le_add_of_nonneg_right zero_le_one)

private theorem inductiveNaturalsCases :
    ∀ x ∈ InductiveNaturals, x = 1 ∨ ∃ y ∈ InductiveNaturals, x = y + 1 := by
  apply inductiveNaturalsInduction (fun x => x = 1 ∨ ∃ y ∈ InductiveNaturals, x = y + 1)
  · exact Or.inl rfl
  · exact fun x hx _ => Or.inr ⟨x, hx, rfl⟩

private theorem inductiveNaturalsGap :
    ∀ x ∈ InductiveNaturals, ∀ y ∈ InductiveNaturals, y < x → y + 1 ≤ x := by
  apply inductiveNaturalsInduction (fun x => ∀ y ∈ InductiveNaturals, y < x → y + 1 ≤ x)
  · intro y hy hlt
    exact ((inductiveNaturalsOneLe y hy).not_gt hlt).elim
  · intro x hx ih y hy hlt
    rcases inductiveNaturalsCases y hy with rfl | ⟨z, hz, rfl⟩
    · exact add_le_add_left (inductiveNaturalsOneLe x hx) 1
    · exact add_le_add_left (ih z hz (lt_of_add_lt_add_right hlt)) 1

theorem exercise_1_11_4_e (S : Set ℝ) (hS : S ⊆ InductiveNaturals) (hne : S.Nonempty) :
    ∃ m, IsLeast S m := by
  by_contra hno
  have strict (x : ℝ) (hl : x ∈ lowerBounds S) : ∀ y ∈ S, x < y := by
    intro y hy
    exact lt_of_le_of_ne (hl hy) (fun h => hno ⟨x, h.symm ▸ hy, hl⟩)
  have below : ∀ x ∈ InductiveNaturals, ∀ y ∈ S, x < y := by
    apply inductiveNaturalsInduction (fun x => ∀ y ∈ S, x < y)
    · exact strict 1 (fun {y} hy => inductiveNaturalsOneLe y (hS hy))
    · intro x hx ih
      exact strict (x + 1) (fun {y} hy => inductiveNaturalsGap y (hS hy) x hx (ih y hy))
  obtain ⟨x, hx⟩ := hne
  exact (lt_irrefl x) (below x (hS hx) x hx)

abbrev LeastElementOfInductiveNaturalsSubset := exercise_1_11_4_e

theorem p048_l26 : InductiveNaturals = range (fun n : ℕ => (n : ℝ) + 1) := by
  apply Set.Subset.antisymm
  · have hi : RealInductiveSet (range fun n : ℕ => (n : ℝ) + 1) := by
      refine ⟨⟨0, by simp⟩, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, by simp⟩
    exact exercise_1_11_4_b.2 hi
  · rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simpa using naturalsInductive.1
    | succ n ih => simpa only [Nat.cast_succ] using naturalsInductive.2 _ ih

abbrev InductiveNaturalsAsShiftedCasts := p048_l26

end Bruckner.ElementaryRealAnalysis.Chapter01
