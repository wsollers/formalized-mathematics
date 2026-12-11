import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Segments

/-! Finite order examples: a smallest element of a finite nonempty chain,
and Figure 6's four-point partial order without a least upper bound. -/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

universe u
variable {α : Type u}

theorem nonemptyChainListMinimum (P : PartialOrderData α) (hc : chain P)
    (a : α) (xs : List α) :
    ∃ l, (l = a ∨ l ∈ xs) ∧ lowerBound P (fun x => x = a ∨ x ∈ xs) l := by
  induction xs with
  | nil =>
    refine ⟨a, Or.inl rfl, ?_⟩
    intro x hx
    cases hx with
    | inl h => subst x; exact P.refl a
    | inr h => cases h
  | cons b bs ih =>
    obtain ⟨l, hl, hlow⟩ := ih
    cases hc b l with
    | inl hbl =>
      refine ⟨b, Or.inr (List.mem_cons.mpr (Or.inl rfl)), ?_⟩
      intro x hx
      cases hx with
      | inl h => exact P.trans hbl (hlow x (Or.inl h))
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h => subst x; exact P.refl b
        | inr h => exact P.trans hbl (hlow x (Or.inr h))
    | inr hlb =>
      refine ⟨l, hl.elim Or.inl (fun h => Or.inr (List.mem_cons.mpr (Or.inr h))), ?_⟩
      intro x hx
      cases hx with
      | inl h => exact hlow x (Or.inl h)
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h => subst x; exact hlb
        | inr h => exact hlow x (Or.inr h)

/-- A finite nonempty carrier is given by an exhaustive head-and-tail enumeration. -/
theorem finiteChainHasSmallestElement (P : PartialOrderData α) (hc : chain P)
    (hfinite : ∃ a xs, ∀ x : α, x = a ∨ x ∈ (xs : List α)) :
    ∃ l, bottomElement P l := by
  obtain ⟨a, xs, hall⟩ := hfinite
  obtain ⟨l, _, hl⟩ := nonemptyChainListMinimum P hc a xs
  exact ⟨l, fun x => hl x (hall x)⟩
abbrev FiniteChainHasSmallestElement := @finiteChainHasSmallestElement

/-- Figure 6: a=0, b=1, c=2, d=3, with all four lower-to-upper comparisons. -/
def fourPointOrder : PartialOrderData (Fin 4) where
  le := fun a b => a = b ∨ a.val < 2 ∧ 2 ≤ b.val
  refl := by decide
  antisymm := by decide
  trans := by decide

theorem fourPointSetWithoutLeastUpperBound :
    upperBound fourPointOrder (pairSet 0 1) 2 ∧
    upperBound fourPointOrder (pairSet 0 1) 3 ∧
    ¬ ∃ u, leastUpperBound fourPointOrder (pairSet 0 1) u := by
  unfold leastUpperBound upperBound pairSet fourPointOrder
  decide
abbrev FourPointSetWithoutLeastUpperBound := @fourPointSetWithoutLeastUpperBound

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
