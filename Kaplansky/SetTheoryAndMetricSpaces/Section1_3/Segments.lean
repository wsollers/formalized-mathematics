import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Chains

/-! Exercise 12, printed 14: conditional completeness and lower segments.
Nonempty bounded subsets are used, as recorded in DOMAIN_AUDIT.md. -/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

universe u
variable {α : Type u}

def segmentEndpointProperty (P : PartialOrderData α) : Prop :=
  ∀ S : SetOf α, lowerSegment P S → (∃ x, S x) → (∃ y, ¬ S y) →
    ∃ u, S = (fun x => P.le x u) ∨ S = (fun x => strictComparison P x u)

theorem outsideLowerSegmentBounds (P : PartialOrderData α) (hc : chain P)
    (S : SetOf α) (hS : lowerSegment P S) {y : α} (hy : ¬ S y) :
    upperBound P S y := by
  classical
  intro s hs
  cases hc s y with
  | inl h => exact h
  | inr h =>
    by_cases he : y = s
    · exact False.elim (hy (he.symm ▸ hs))
    · exact False.elim (hy (hS s hs y ⟨h, he⟩))

theorem exercise_12 (P : PartialOrderData α) (hc : chain P) :
    conditionallyCompleteLattice P ↔ segmentEndpointProperty P := by
  classical
  constructor
  · intro hcomplete S hS hne ⟨y, hy⟩
    obtain ⟨u, hu⟩ := (hcomplete.2 S hne).1
      ⟨y, outsideLowerSegmentBounds P hc S hS hy⟩
    refine ⟨u, ?_⟩
    by_cases hSu : S u
    · left
      apply Section1_1.setExtensionality.mpr
      intro x
      constructor
      · exact hu.1 x
      · intro hx
        by_cases he : x = u
        · exact he.symm ▸ hSu
        · exact hS u hSu x ⟨hx, he⟩
    · right
      apply Section1_1.setExtensionality.mpr
      intro x
      constructor
      · intro hx
        exact ⟨hu.1 x hx, fun he => hSu (he ▸ hx)⟩
      · intro hx
        apply Classical.byContradiction
        intro hn
        have hb := outsideLowerSegmentBounds P hc S hS hn
        exact hx.2 (P.antisymm hx.1 (hu.2 x hb))
  · intro hsegments
    have hlattice := (exercise_6 P hc).1
    have hsup : ∀ S : SetOf α, (∃ x, S x) → (∃ u, upperBound P S u) →
        ∃ u, leastUpperBound P S u := by
      intro S ⟨s, hs⟩ ⟨b, hb⟩
      let D : SetOf α := fun x => ∃ t, S t ∧ P.le x t
      have hD : lowerSegment P D := by
        intro x ⟨t, ht, hxt⟩ a hax
        exact ⟨t, ht, P.trans hax.1 hxt⟩
      -- An upper bound already in D is automatically a least upper bound.
      by_cases hex : ∃ v, upperBound P S v ∧ D v
      · obtain ⟨v, hv, t, ht, hvt⟩ := hex
        exact ⟨v, hv, fun w hw => P.trans hvt (hw t ht)⟩
      · have hnot : ¬ D b := fun hd => hex ⟨b, hb, hd⟩
        obtain ⟨u, hu⟩ := hsegments D hD ⟨s, s, hs, P.refl s⟩ ⟨b, hnot⟩
        cases hu with
        | inl he =>
          have huD : D u := by rw [he]; exact P.refl u
          obtain ⟨t, ht, hut⟩ := huD
          refine ⟨u, ?_, fun w hw => P.trans hut (hw t ht)⟩
          intro x hx
          have hxD : D x := ⟨x, hx, P.refl x⟩
          rw [he] at hxD
          exact hxD
        | inr he =>
          refine ⟨u, ?_, ?_⟩
          · intro x hx
            have hxD : D x := ⟨x, hx, P.refl x⟩
            rw [he] at hxD
            exact hxD.1
          · intro v hv
            by_cases huv : P.le u v
            · exact huv
            · have hvne : v ≠ u := by
                intro heq
                subst v
                exact huv (P.refl u)
              have hvD : D v := by
                rw [he]
                exact ⟨(hc u v).resolve_left huv, hvne⟩
              exact False.elim (hex ⟨v, hv, hvD⟩)
    exact ⟨hlattice, fun S hne => ⟨hsup S hne,
      fun hb => exercise_11 P hlattice hsup S hne hb⟩⟩
abbrev ConditionalCompletenessIffSegmentEndpoints := @exercise_12

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
