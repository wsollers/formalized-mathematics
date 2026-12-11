import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.PowerSet

/-! Chains as distributive lattices and nonempty finite lattice subsets.
Source: printed 12-13 (PDF 26 line 34 and PDF 27 Exercise 6). -/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

universe u
variable {α : Type u}

noncomputable def chainLatticeOperations (P : PartialOrderData α) (h : chain P) :
    LatticeOperations P := by
  classical
  exact {
    join := fun a b => if P.le a b then b else a
    meet := fun a b => if P.le a b then a else b
    le_join_left := by
      intro a b
      by_cases hab : P.le a b
      · simp [hab]
      · simpa [hab] using P.refl a
    le_join_right := by
      intro a b
      by_cases hab : P.le a b
      · simpa [hab] using P.refl b
      · simpa [hab] using (h a b).resolve_left hab
    join_le := by
      intro a b c hac hbc
      by_cases hab : P.le a b
      · simpa [hab] using hbc
      · simpa [hab] using hac
    meet_le_left := by
      intro a b
      by_cases hab : P.le a b
      · simpa [hab] using P.refl a
      · simpa [hab] using (h a b).resolve_left hab
    meet_le_right := by
      intro a b
      by_cases hab : P.le a b
      · simp [hab]
      · simpa [hab] using P.refl b
    le_meet := by
      intro a b c hca hcb
      by_cases hab : P.le a b
      · simpa [hab] using hca
      · simpa [hab] using hcb }

theorem chainOperationsDistributive (P : PartialOrderData α) (h : chain P)
    (O : LatticeOperations P) : distributiveLattice O := by
  have hd : ∀ a b c, O.meet a (O.join b c) = O.join (O.meet a b) (O.meet a c) := by
    intro a b c
    cases h b c with
    | inl hbc =>
      have hm := O.le_meet a c (O.meet a b) (O.meet_le_left a b)
        (P.trans (O.meet_le_right a b) hbc)
      rw [joinEqRight O hbc, joinEqRight O hm]
    | inr hcb =>
      have hj : O.join b c = b := (joinComm O b c).trans (joinEqRight O hcb)
      have hm := O.le_meet a b (O.meet a c) (O.meet_le_left a c)
        (P.trans (O.meet_le_right a c) hcb)
      rw [hj, joinComm O (O.meet a b) (O.meet a c), joinEqRight O hm]
  exact ⟨hd, joinDistributesOfMeet O hd⟩

theorem exercise_6 (P : PartialOrderData α) (h : chain P) :
    lattice P ∧ ∃ O : LatticeOperations P, distributiveLattice O := by
  let O := chainLatticeOperations P h
  exact ⟨operationsGiveLattice O, O, chainOperationsDistributive P h O⟩
abbrev ChainIsDistributiveLattice := @exercise_6

theorem nonemptyListSupremum {P : PartialOrderData α} (O : LatticeOperations P)
    (a : α) (xs : List α) : ∃ u, leastUpperBound P (fun x => x = a ∨ x ∈ xs) u := by
  induction xs with
  | nil =>
    refine ⟨a, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h => subst x; exact P.refl a
      | inr h => cases h
    · intro u hu
      exact hu a (Or.inl rfl)
  | cons b bs ih =>
    -- The induction hypothesis enumerates a and bs. Insert b as the new join.
    obtain ⟨v, hv⟩ := ih
    refine ⟨O.join b v, ?_, ?_⟩
    · intro x hx
      cases hx with
      | inl h => exact P.trans (hv.1 x (Or.inl h)) (O.le_join_right b v)
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h => subst x; exact O.le_join_left b v
        | inr h => exact P.trans (hv.1 x (Or.inr h)) (O.le_join_right b v)
    · intro u hu
      apply O.join_le
      · exact hu b (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
      · apply hv.2 u
        intro x hx
        exact hu x (hx.elim Or.inl (fun h => Or.inr (List.mem_cons.mpr (Or.inr h))))

/-- Finite nonempty sets are represented by a head and a finite enumeration.
Repetitions are allowed; no cardinality or decidable-equality assumption is used. -/
theorem nonemptyFiniteSubsetHasBounds {P : PartialOrderData α} (O : LatticeOperations P)
    (S : SetOf α) (hfinite : ∃ a xs, ∀ x, S x ↔ x = a ∨ x ∈ (xs : List α)) :
    (∃ u, leastUpperBound P S u) ∧ ∃ l, greatestLowerBound P S l := by
  obtain ⟨a, xs, hs⟩ := hfinite
  have he : S = (fun x => x = a ∨ x ∈ xs) := Section1_1.setExtensionality.mpr hs
  rw [he]
  exact ⟨nonemptyListSupremum O a xs, nonemptyListSupremum (dualOperations O) a xs⟩
abbrev NonemptyFiniteSubsetHasBounds := @nonemptyFiniteSubsetHasBounds

/-- Exercise 13 includes the empty convex set. Both witnesses then are empty. -/
theorem exercise_13 (P : PartialOrderData α) (_hchain : chain P)
    (S : SetOf α) (hS : convexSubset P S) :
    ∃ L U : SetOf α, lowerSegment P L ∧ upperSegment P U ∧
      S = Section1_2.intersection L U := by
  classical
  let L : SetOf α := fun x => ∃ s, S s ∧ P.le x s
  let U : SetOf α := fun x => ∃ s, S s ∧ P.le s x
  refine ⟨L, U, ?_, ?_, ?_⟩
  · intro x hx a hax
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, P.trans hax.1 hxs⟩
  · intro x hx a hxa
    obtain ⟨s, hs, hsx⟩ := hx
    exact ⟨s, hs, P.trans hsx hxa.1⟩
  · apply Section1_1.setExtensionality.mpr
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, hx, P.refl x⟩, ⟨x, hx, P.refl x⟩⟩
    · intro ⟨⟨b, hb, hxb⟩, ⟨a, ha, hax⟩⟩
      by_cases haxEq : a = x
      · exact haxEq ▸ ha
      by_cases hxbEq : x = b
      · exact hxbEq.symm ▸ hb
      exact hS a b ha hb x ⟨hax, haxEq⟩ ⟨hxb, hxbEq⟩
abbrev ConvexSubsetIsIntersectionOfSegments := @exercise_13

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
