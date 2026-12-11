import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.ExtendedReals

/-!
# A bounded rational chain without a supremum

Section 1.3, printed 11-12 (PDF 25-26). The carrier is zero together with
Landau's positive rational classes at most two, embedded into the constructed
reals. The subset is exactly those members whose square is less than two.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

open Landau.FoundationsOfAnalysis

local infix:50 " <ᵣ " => ChapterII.definition_19
local infix:50 " ≤ᵣ " => ChapterII.definition_21
local infixl:70 " *ᵣ " => ChapterII.definition_24

def rationalTwo : ChapterII.Rational := ChapterII.definition_26 (ChapterI.successor 1)

def sqrtTwoCut : ChapterIII.Cut :=
  ChapterIII.squareRootCut (ChapterIII.definition_41 rationalTwo)

theorem sqrtTwoMembership (q : ChapterII.Rational) :
    sqrtTwoCut.val q ↔ q *ᵣ q <ᵣ rationalTwo := Iff.rfl

theorem twoNotBelowSqrtTwo : ¬ sqrtTwoCut.val rationalTwo := by
  rw [sqrtTwoMembership]
  unfold rationalTwo ChapterII.definition_26
  rw [ChapterII.rational_mul_ofFraction, ChapterII.rational_less_iff]
  simp [ChapterII.definition_10, ChapterII.definition_15, ChapterI.lt_iff_val,
    ChapterI.mul_val, ChapterI.successor_val, ChapterI.one_val]

theorem sqrtTwoIsIrrational : ChapterIII.definition_42 sqrtTwoCut := by
  rintro ⟨q, hq⟩
  have hs := ChapterIII.squareRootCut_square (ChapterIII.definition_41 rationalTwo)
  change ChapterIII.definition_36 sqrtTwoCut sqrtTwoCut = _ at hs
  rw [hq, ← ChapterIII.rationalCut_mul] at hs
  have he := (ChapterIII.theorem_154 (q *ᵣ q) rationalTwo).2.1.mpr hs
  obtain ⟨⟨x, y⟩, rfl⟩ := ChapterII.rational_cases q
  rw [ChapterII.rational_mul_ofFraction] at he
  have hn := (ChapterII.rational_eq_iff _ _).mp he
  have hv := congrArg ChapterI.Natural.val hn
  change (x.val * x.val) * 1 = (1 + 1) * (y.val * y.val) at hv
  simp only [Nat.mul_one] at hv
  exact ChapterIII.nat_square_ne_twice_square y.val x.val y.positive hv

def positiveRationalReal (q : ChapterII.Rational) : KaplanskyReal :=
  .positive (ChapterIII.definition_37 q)

theorem positiveRationalReal_le (q r : ChapterII.Rational) :
    realPartialOrder.le (positiveRationalReal q) (positiveRationalReal r) ↔ q ≤ᵣ r := by
  change (ChapterIII.definition_30 (ChapterIII.definition_37 r) (ChapterIII.definition_37 q) ∨
    ChapterIV.definition_43.positive (ChapterIII.definition_37 q) =
      ChapterIV.definition_43.positive (ChapterIII.definition_37 r)) ↔ _
  rw [ChapterIV.cut_greater_reverse_iff, ChapterIII.rationalCut_less_iff,
    ChapterIV.definition_43.positive.injEq, ← (ChapterIII.theorem_154 q r).2.1]
  rfl

def rationalInterval := {x : KaplanskyReal // x = .zero ∨
  ∃ q : ChapterII.Rational, x = positiveRationalReal q ∧ q ≤ᵣ rationalTwo}

def rationalIntervalOrder : PartialOrderData rationalInterval :=
  inducedPartialOrder realPartialOrder _

def rationalIntervalZero : rationalInterval := ⟨.zero, Or.inl rfl⟩

def rationalIntervalPoint (q : ChapterII.Rational) (hq : q ≤ᵣ rationalTwo) :
    rationalInterval := ⟨positiveRationalReal q, Or.inr ⟨q, rfl, hq⟩⟩

def rationalIntervalTwo : rationalInterval := rationalIntervalPoint rationalTwo (Or.inr rfl)

def rationalSquareBelowTwo (x : rationalInterval) : Prop :=
  x.val = .zero ∨ ∃ q : ChapterII.Rational,
    x.val = positiveRationalReal q ∧ q *ᵣ q <ᵣ rationalTwo

theorem rationalIntervalEndpoints :
    bottomElement rationalIntervalOrder rationalIntervalZero ∧
      topElement rationalIntervalOrder rationalIntervalTwo := by
  constructor
  · intro x
    change realPartialOrder.le .zero x.val
    rcases x.property with hz | ⟨q, hq, _⟩
    · rw [hz]; exact realPartialOrder.refl _
    · rw [hq]; exact Or.inl trivial
  · intro x
    change realPartialOrder.le x.val (positiveRationalReal rationalTwo)
    rcases x.property with hz | ⟨q, hq, hq2⟩
    · rw [hz]; exact Or.inl trivial
    · rw [hq]; exact (positiveRationalReal_le q rationalTwo).mpr hq2

theorem sqrtTwoMemberInInterval {q : ChapterII.Rational} (hq : sqrtTwoCut.val q) :
    q ≤ᵣ rationalTwo :=
  Or.inl (sqrtTwoCut.property.2.2.1 q rationalTwo hq twoNotBelowSqrtTwo)

theorem rationalIntervalUpperIff (q : ChapterII.Rational) (hq : q ≤ᵣ rationalTwo) :
    upperBound rationalIntervalOrder rationalSquareBelowTwo (rationalIntervalPoint q hq) ↔
      ¬ sqrtTwoCut.val q := by
  constructor
  · intro hb hmem
    obtain ⟨r, hr, hqr⟩ :=
      ((ChapterIII.Section1.CutCharacterization _).mp sqrtTwoCut.property).2.2.2 q hmem
    have hbound := hb (rationalIntervalPoint r (sqrtTwoMemberInInterval hr))
      (Or.inr ⟨r, rfl, (sqrtTwoMembership r).mp hr⟩)
    have hrq := (positiveRationalReal_le r q).mp hbound
    have hirr := ChapterII.theorem_87 (Or.inl ⟨hrq, hqr⟩)
    exact (ChapterII.theorem_81 r r).2.2.1 ⟨rfl, hirr⟩
  · intro hupper x hx
    change realPartialOrder.le x.val (positiveRationalReal q)
    rcases hx with hz | ⟨r, hr, hrs⟩
    · rw [hz]; exact Or.inl trivial
    · rw [hr]
      exact (positiveRationalReal_le r q).mpr
        (Or.inl (sqrtTwoCut.property.2.2.1 r q ((sqrtTwoMembership r).mpr hrs) hupper))

theorem rationalSquareBelowTwoHasNoSupremum :
    ¬ ∃ u, leastUpperBound rationalIntervalOrder rationalSquareBelowTwo u := by
  classical
  rintro ⟨u, hu⟩
  rcases u.property with hz | ⟨q, hq, hq2⟩
  · obtain ⟨r, hr⟩ := sqrtTwoCut.property.1
    have h := hu.1 (rationalIntervalPoint r (sqrtTwoMemberInInterval hr))
      (Or.inr ⟨r, rfl, (sqrtTwoMembership r).mp hr⟩)
    change realPartialOrder.le (positiveRationalReal r) u.val at h
    rw [hz] at h
    rcases h with h | h
    · exact h
    · cases h
  · have he : u = rationalIntervalPoint q hq2 := Subtype.ext hq
    rw [he] at hu
    have hleast : ChapterIII.leastUpperNumber sqrtTwoCut q := by
      refine ⟨(rationalIntervalUpperIff q hq2).mp hu.1, ?_⟩
      intro r hr
      by_cases hr2 : r ≤ᵣ rationalTwo
      · exact (positiveRationalReal_le q r).mp
          (hu.2 (rationalIntervalPoint r hr2) ((rationalIntervalUpperIff r hr2).mpr hr))
      · have h2r : rationalTwo ≤ᵣ r := by
          rcases (ChapterII.theorem_81 r rationalTwo).1 with h | h | h
          · exact False.elim (hr2 (Or.inr h))
          · exact Or.inl (ChapterII.theorem_82 h)
          · exact False.elim (hr2 (Or.inl h))
        exact ChapterII.theorem_88 hq2 h2r
    exact sqrtTwoIsIrrational ⟨q, (ChapterIII.leastUpperNumber_iff sqrtTwoCut q).mp hleast⟩

theorem boundedRationalIntervalNotComplete :
    chain rationalIntervalOrder ∧
    bottomElement rationalIntervalOrder rationalIntervalZero ∧
    topElement rationalIntervalOrder rationalIntervalTwo ∧
    (¬ ∃ u, leastUpperBound rationalIntervalOrder rationalSquareBelowTwo u) ∧
    ¬ completeLattice rationalIntervalOrder := by
  refine ⟨realSubsetsAreChains _, rationalIntervalEndpoints.1,
    rationalIntervalEndpoints.2, rationalSquareBelowTwoHasNoSupremum, ?_⟩
  intro hc
  exact rationalSquareBelowTwoHasNoSupremum (hc.2 rationalSquareBelowTwo).1
abbrev BoundedRationalIntervalNotComplete := boundedRationalIntervalNotComplete

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
