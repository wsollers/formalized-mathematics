import Landau.FoundationsOfAnalysis.ChapterIII.Reciprocals

/-!
# Rational cuts and their arithmetic

Source: SRC-000372, Chapter III §5, printed pp. 61–64 (PDF 75–78).
The rational and cut types remain distinct; the numbered results prove that
the map R ↦ R* preserves and reflects the stated comparisons and operations.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infix:50 " >ᵣ " => ChapterII.definition_18
local infixl:65 " +ᵣ " => ChapterII.definition_22
local infixl:70 " *ᵣ " => ChapterII.definition_24
local infixl:65 " +𝚌 " => definition_34
local infixl:70 " *𝚌 " => definition_36

def definition_39 (ξ : Cut) : Prop := ∃ X : Rational, ξ = definition_37 X
abbrev IsRationalCut := definition_39

def definition_40 (ξ : Cut) : Prop :=
  ∃ x : ChapterI.Natural, ξ = definition_37 (ChapterII.definition_26 x)
abbrev IsIntegralCut := definition_40

theorem rationalCut_less_iff (X Y : Rational) :
    definition_31 (definition_37 X) (definition_37 Y) ↔ X <ᵣ Y := by
  constructor
  · rintro ⟨Z, hZX, hZY⟩
    rcases (ChapterII.theorem_81 X Y).1 with he | hg | hl
    · exact False.elim (hZX (he.symm ▸ hZY))
    · exact False.elim (hZX (ChapterII.theorem_86 hZY (ChapterII.theorem_82 hg)))
    · exact hl
  · intro h
    exact ⟨X, fun hx => (ChapterII.theorem_81 X X).2.2.1 ⟨rfl, hx⟩, h⟩

/-- Theorem 154 includes the converse for each of the three comparisons. -/
theorem theorem_154 (X Y : Rational) :
    (X >ᵣ Y ↔ definition_30 (definition_37 X) (definition_37 Y)) ∧
    (X = Y ↔ definition_37 X = definition_37 Y) ∧
    (X <ᵣ Y ↔ definition_31 (definition_37 X) (definition_37 Y)) := by
  have greater : X >ᵣ Y ↔ definition_30 (definition_37 X) (definition_37 Y) :=
    ⟨fun h => theorem_122 ((rationalCut_less_iff Y X).mpr (ChapterII.theorem_82 h)),
      fun h => ChapterII.theorem_83 ((rationalCut_less_iff Y X).mp (theorem_121 h))⟩
  refine ⟨greater, ⟨fun h => congrArg definition_37 h, ?_⟩, (rationalCut_less_iff X Y).symm⟩
  intro he
  rcases (ChapterII.theorem_81 X Y).1 with h | h | h
  · exact h
  · exact False.elim ((theorem_123 _ _).2.1 ⟨he, greater.mp h⟩)
  · exact False.elim ((theorem_123 _ _).2.2.1 ⟨he, (rationalCut_less_iff X Y).mpr h⟩)
abbrev RationalCutPreservesAndReflectsComparison := theorem_154

theorem rationalCut_add (X Y : Rational) :
    definition_37 (X +ᵣ Y) = definition_37 X +𝚌 definition_37 Y := by
  apply Subtype.ext
  funext U
  apply propext
  constructor
  · intro hU
    let T := ChapterII.definition_27 U (X +ᵣ Y)
    let one := ChapterII.definition_26 1
    have he : (X +ᵣ Y) *ᵣ T = U := (ChapterII.rational_division_spec U (X +ᵣ Y)).1
    have hT : T <ᵣ one := by
      apply (ChapterII.theorem_106 T one (X +ᵣ Y)).2.2
      rw [ChapterII.theorem_102 T (X +ᵣ Y), he, ChapterII.theorem_102 one (X +ᵣ Y)]
      exact (ChapterII.Section5.RationalMultiplicationByOne _).symm ▸ hU
    have shrink (A : Rational) : A *ᵣ T <ᵣ A := by
      have hm := (ChapterII.theorem_105 T one A).2.2 hT
      rw [ChapterII.theorem_102 T A, ChapterII.theorem_102 one A] at hm
      change A *ᵣ T <ᵣ A *ᵣ ChapterII.definition_26 1 at hm
      rw [ChapterII.Section5.RationalMultiplicationByOne] at hm
      exact hm
    refine ⟨X *ᵣ T, Y *ᵣ T, shrink X, shrink Y, ?_⟩
    rw [← he, ChapterII.theorem_102 (X +ᵣ Y) T, ChapterII.theorem_104,
      ChapterII.theorem_102 T X, ChapterII.theorem_102 T Y]
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact ChapterII.theorem_82 (ChapterII.theorem_98 X A Y B
      (ChapterII.theorem_83 hA) (ChapterII.theorem_83 hB))

theorem rationalCut_mul (X Y : Rational) :
    definition_37 (X *ᵣ Y) = definition_37 X *𝚌 definition_37 Y := by
  apply Subtype.ext
  funext U
  apply propext
  constructor
  · intro hU
    let A := ChapterII.definition_27 U Y
    have hAY : A *ᵣ Y = U := by
      rw [ChapterII.theorem_102 A Y]
      exact (ChapterII.rational_division_spec U Y).1
    have hAX : A <ᵣ X := by
      apply (ChapterII.theorem_106 A X Y).2.2
      rw [hAY]
      exact hU
    rcases ChapterII.theorem_91 hAX with ⟨B, hAB, hBX⟩
    let C := ChapterII.definition_27 U B
    have hBC : B *ᵣ C = U := (ChapterII.rational_division_spec U B).1
    have hCY : C <ᵣ Y := by
      apply (ChapterII.theorem_106 C Y B).2.2
      rw [ChapterII.theorem_102 C B, hBC, ChapterII.theorem_102 Y B, ← hAY]
      exact (ChapterII.theorem_105 A B Y).2.2 hAB
    exact ⟨B, C, hBX, hCY, hBC.symm⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact ChapterII.theorem_82 (ChapterII.theorem_107 X A Y B
      (ChapterII.theorem_83 hA) (ChapterII.theorem_83 hB))

/-- Theorem 155 includes all four operations; subtraction retains its domain. -/
theorem theorem_155 (X Y : Rational) :
    (definition_37 (X +ᵣ Y) = definition_37 X +𝚌 definition_37 Y) ∧
    (∀ h : X >ᵣ Y, definition_37 (ChapterII.definition_23 X Y h) =
      definition_35 (definition_37 X) (definition_37 Y) ((theorem_154 X Y).1.mp h)) ∧
    (definition_37 (X *ᵣ Y) = definition_37 X *𝚌 definition_37 Y) ∧
    (definition_37 (ChapterII.definition_27 X Y) = definition_38 (definition_37 X) (definition_37 Y)) := by
  refine ⟨rationalCut_add X Y, ?_, rationalCut_mul X Y, ?_⟩
  · intro h
    apply (cut_subtraction_spec (definition_37 X) (definition_37 Y) ((theorem_154 X Y).1.mp h)).2
    rw [← rationalCut_add, (ChapterII.rational_subtraction_spec X Y h).1]
  · apply (cut_division_spec (definition_37 X) (definition_37 Y)).2
    rw [← rationalCut_mul, (ChapterII.rational_division_spec X Y).1]
abbrev RationalCutPreservesArithmetic := theorem_155

def IntegralCut := {ξ : Cut // definition_40 ξ}

def integralCutOfNatural (x : ChapterI.Natural) : IntegralCut :=
  ⟨definition_37 (ChapterII.definition_26 x), x, rfl⟩

theorem integralCut_cases (I : IntegralCut) : ∃ x, I = integralCutOfNatural x := by
  rcases I.property with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

theorem integralCutOfNatural_injective {x y : ChapterI.Natural}
    (h : integralCutOfNatural x = integralCutOfNatural y) : x = y := by
  have he := (theorem_154 (ChapterII.definition_26 x) (ChapterII.definition_26 y)).2.1.mpr
    (congrArg Subtype.val h)
  exact (ChapterII.theorem_111 x y).2.1.mp ((ChapterII.rational_eq_iff (x, 1) (y, 1)).mp he)

noncomputable def integralCutToNatural (I : IntegralCut) : ChapterI.Natural :=
  Classical.choose (integralCut_cases I)

theorem integralCutToNatural_spec (I : IntegralCut) : integralCutOfNatural (integralCutToNatural I) = I :=
  (Classical.choose_spec (integralCut_cases I)).symm

theorem integralCutToNatural_ofNatural (x : ChapterI.Natural) :
    integralCutToNatural (integralCutOfNatural x) = x :=
  integralCutOfNatural_injective (integralCutToNatural_spec (integralCutOfNatural x))

noncomputable def integralCutSuccessor (I : IntegralCut) : IntegralCut :=
  integralCutOfNatural (ChapterI.successor (integralCutToNatural I))

theorem integralCutSuccessor_ofNatural (x : ChapterI.Natural) :
    integralCutSuccessor (integralCutOfNatural x) = integralCutOfNatural (ChapterI.successor x) := by
  rw [integralCutSuccessor, integralCutToNatural_ofNatural]

/-- Theorem 156 verifies all five Peano properties on the actual integral-cut
subtype, with the source's specified one and successor. -/
theorem theorem_156 :
    (∃ I : IntegralCut, I = integralCutOfNatural 1) ∧
    (∀ I : IntegralCut, UniqueExists (fun J => J = integralCutSuccessor I)) ∧
    (∀ I : IntegralCut, integralCutSuccessor I ≠ integralCutOfNatural 1) ∧
    (∀ I J : IntegralCut, integralCutSuccessor I = integralCutSuccessor J → I = J) ∧
    (∀ P : IntegralCut → Prop, P (integralCutOfNatural 1) →
      (∀ I, P I → P (integralCutSuccessor I)) → ∀ I, P I) := by
  refine ⟨⟨integralCutOfNatural 1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro I
    exact ⟨integralCutSuccessor I, rfl, fun _ h => h⟩
  · intro I h
    exact ChapterI.axiom_3 _ (integralCutOfNatural_injective h)
  · intro I J h
    have hn := ChapterI.axiom_4 (integralCutOfNatural_injective h)
    rw [← integralCutToNatural_spec I, ← integralCutToNatural_spec J, hn]
  · intro P base step I
    have induction := ChapterI.axiom_5 (fun x => P (integralCutOfNatural x)) base
      (fun x hx => by simpa only [integralCutSuccessor_ofNatural] using step (integralCutOfNatural x) hx)
    rw [← integralCutToNatural_spec I]
    exact induction (integralCutToNatural I)
abbrev IntegralCutsSatisfyThePeanoAxioms := theorem_156

/-- Definition 41 transfers the rational's name to its corresponding cut.
Keeping this map explicit prevents silently mixing the two number systems. -/
def definition_41 (X : Rational) : Cut := definition_37 X
abbrev RationalNumberAsCut := definition_41

end Landau.FoundationsOfAnalysis.ChapterIII
