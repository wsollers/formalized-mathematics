import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.PositiveIntegers

/-! Exercise 2, printed 13 (PDF 27, lines 29-30).
The audited hypothesis concerns nonempty subsets and extrema that belong to
those subsets, not merely external bounds. The empty carrier is allowed.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

def memberExtrema (P : PartialOrderData α) (S : SetOf α) : Prop :=
  (∃ b, S b ∧ lowerBound P S b) ∧ (∃ t, S t ∧ upperBound P S t)

theorem subsetMinimaWellFounded (P : PartialOrderData α)
    (hmin : ∀ S : SetOf α, (∃ x, S x) → ∃ b, S b ∧ lowerBound P S b) :
    WellFounded (strictComparison P) := by
  classical
  constructor
  intro a
  apply Classical.byContradiction
  intro ha
  obtain ⟨m, hm, hleast⟩ := hmin (fun x => ¬ Acc (strictComparison P) x) ⟨a, ha⟩
  apply hm
  constructor
  intro y hy
  by_cases hacc : Acc (strictComparison P) y
  · exact hacc
  · exact False.elim (hy.2 (P.antisymm hy.1 (hleast y hacc)))

theorem finitePrincipalLowerSets (P : PartialOrderData α)
    (hwf : WellFounded (strictComparison P))
    (hmax : ∀ S : SetOf α, (∃ x, S x) → ∃ t, S t ∧ upperBound P S t) :
    ∀ a, ∃ xs : List α, ∀ x, P.le x a ↔ x ∈ xs := by
  classical
  intro a
  induction a using hwf.induction with
  | h a ih =>
    by_cases hn : ∃ x, strictComparison P x a
    · obtain ⟨m, hm, hgreatest⟩ := hmax (fun x => strictComparison P x a) hn
      obtain ⟨xs, hxs⟩ := ih m hm
      refine ⟨a :: xs, ?_⟩
      intro x
      constructor
      · intro hx
        by_cases he : x = a
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons.mpr (Or.inr ((hxs x).mp (hgreatest x ⟨hx, he⟩)))
      · intro hx
        rcases List.mem_cons.mp hx with he | hx
        · subst x; exact P.refl a
        · exact P.trans ((hxs x).mpr hx) hm.1
    · refine ⟨[a], ?_⟩
      intro x
      constructor
      · intro hx
        have he : x = a := Classical.byContradiction (fun he => hn ⟨x, hx, he⟩)
        simp [he]
      · intro hx
        have he : x = a := by simpa using hx
        subst x
        exact P.refl a

theorem exercise_2 (P : PartialOrderData α)
    (hext : ∀ S : SetOf α, (∃ x, S x) → memberExtrema P S) :
    chain P ∧ ∃ xs : List α, ∀ x, x ∈ xs := by
  classical
  constructor
  · intro a b
    obtain ⟨m, hm, hmax⟩ := (hext (pairSet a b) ⟨a, Or.inl rfl⟩).2
    rcases hm with rfl | rfl
    · exact Or.inr (hmax b (Or.inr rfl))
    · exact Or.inl (hmax a (Or.inl rfl))
  · by_cases hn : ∃ a : α, True
    · obtain ⟨t, _, ht⟩ := (hext (fun _ => True) hn).2
      obtain ⟨xs, hxs⟩ := finitePrincipalLowerSets P
        (subsetMinimaWellFounded P (fun S h => (hext S h).1))
        (fun S h => (hext S h).2) t
      exact ⟨xs, fun x => (hxs x).mp (ht x trivial)⟩
    · exact ⟨[], fun x => False.elim (hn ⟨x, trivial⟩)⟩
abbrev SubsetExtremaForceFiniteChain := @exercise_2

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
