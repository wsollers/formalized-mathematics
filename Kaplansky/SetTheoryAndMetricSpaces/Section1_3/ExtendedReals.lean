import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.RealOrder

/-!
# Extended real numbers

Section 1.3, printed 11 (PDF 25). Two distinct endpoints are adjoined to the
constructed real chain. Dedekind's theorem supplies bounded real suprema;
the endpoints handle empty and unbounded subsets.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

open Landau.FoundationsOfAnalysis.ChapterIV

/-- Non-strict real comparison recovered from the absence of reverse strict comparison. -/
theorem realLeOfNotReverseLt {a b : KaplanskyReal} (h : ¬ definition_46 b a) :
    realPartialOrder.le a b := by
  rcases (theorem_167 a b).1 with he | hg | hl
  · exact Or.inr he
  · exact False.elim (h hg)
  · exact Or.inl hl

/-- Dedekind's partition theorem gives suprema for nonempty bounded real subsets. -/
theorem realBoundedSupremum (S : SetOf KaplanskyReal) (hne : ∃ s, S s)
    (hbounded : ∃ b, upperBound realPartialOrder S b) :
    ∃ u, leastUpperBound realPartialOrder S u := by
  classical
  let A : SetOf KaplanskyReal := fun x => ∃ s, S s ∧ definition_46 x s
  have hnot (y : KaplanskyReal) (hy : ¬ A y) : upperBound realPartialOrder S y := by
    intro s hs
    exact realLeOfNotReverseLt (fun h => hy ⟨s, hs, h⟩)
  have hA : RealPartition A := by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨x, hx⟩ := real_lower_exists s
    obtain ⟨b, hb⟩ := hbounded
    refine ⟨⟨x, s, hs, hx⟩, ⟨b, ?_⟩, ?_⟩
    · rintro ⟨t, ht, hbt⟩
      exact real_le_not_reverse_lt (hb t ht) hbt
    · intro x y hx hy
      obtain ⟨t, ht, hxt⟩ := hx
      exact theorem_172 (Or.inr ⟨hxt, hnot y hy t ht⟩)
  obtain ⟨u, hu, _⟩ := theorem_205 A hA
  have hb := (real_boundary_iff_bounds A u).mp hu
  refine ⟨u, ?_, ?_⟩
  · intro s hs
    apply realLeOfNotReverseLt
    intro hus
    obtain ⟨v, huv, hvs⟩ := real_order_dense hus
    exact real_le_not_reverse_lt (hb.1 v ⟨s, hs, hvs⟩) huv
  · intro b hbound
    apply hb.2 b
    rintro ⟨s, hs, hbs⟩
    exact real_le_not_reverse_lt (hbound s hs) hbs

inductive extendedRealNumbers where
  | bottom
  | finite (value : KaplanskyReal)
  | top
abbrev ExtendedRealNumbers := extendedRealNumbers

def extendedRealLe : extendedRealNumbers → extendedRealNumbers → Prop
  | .bottom, _ => True
  | _, .top => True
  | .finite a, .finite b => realPartialOrder.le a b
  | _, _ => False

def extendedRealOrder : PartialOrderData extendedRealNumbers where
  le := extendedRealLe
  refl := by
    intro a
    cases a with
    | bottom => trivial
    | finite a => exact realPartialOrder.refl a
    | top => trivial
  antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [extendedRealLe]
    exact realPartialOrder.antisymm hab hba
  trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [extendedRealLe]
    exact realPartialOrder.trans hab hbc

theorem extendedRealsFormChain : chain extendedRealOrder := by
  intro a b
  cases a <;> cases b <;> simp [extendedRealOrder, extendedRealLe]
  exact realNumbersFormChain _ _

theorem extendedRealEndpoints :
    bottomElement extendedRealOrder .bottom ∧ topElement extendedRealOrder .top := by
  constructor
  · intro a; cases a <;> trivial
  · intro a; cases a <;> trivial

theorem extendedRealSupremum (S : SetOf extendedRealNumbers) :
    ∃ u, leastUpperBound extendedRealOrder S u := by
  classical
  by_cases ht : S .top
  · refine ⟨.top, (fun s _ => extendedRealEndpoints.2 s), ?_⟩
    intro v hv
    exact hv .top ht
  let R : SetOf KaplanskyReal := fun r => S (.finite r)
  by_cases hne : ∃ r, R r
  · by_cases hb : ∃ b, upperBound realPartialOrder R b
    · obtain ⟨u, hu⟩ := realBoundedSupremum R hne hb
      refine ⟨.finite u, ?_, ?_⟩
      · intro s hs
        cases s with
        | bottom => trivial
        | finite s => exact hu.1 s hs
        | top => exact False.elim (ht hs)
      · intro v hv
        cases v with
        | bottom =>
          obtain ⟨r, hr⟩ := hne
          exact False.elim (hv (.finite r) hr)
        | finite v => exact hu.2 v (fun r hr => hv (.finite r) hr)
        | top => trivial
    · refine ⟨.top, (fun s _ => extendedRealEndpoints.2 s), ?_⟩
      intro v hv
      cases v with
      | bottom =>
        obtain ⟨r, hr⟩ := hne
        exact False.elim (hv (.finite r) hr)
      | finite v => exact False.elim (hb ⟨v, fun r hr => hv (.finite r) hr⟩)
      | top => trivial
  · refine ⟨.bottom, ?_, fun v _ => extendedRealEndpoints.1 v⟩
    intro s hs
    cases s with
    | bottom => trivial
    | finite s => exact False.elim (hne ⟨s, hs⟩)
    | top => exact False.elim (ht hs)

theorem extendedRealCompleteness : completeLattice extendedRealOrder :=
  exercise_10 extendedRealOrder extendedRealSupremum ⟨.bottom, extendedRealEndpoints.1⟩
abbrev ExtendedRealCompleteness := extendedRealCompleteness

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
