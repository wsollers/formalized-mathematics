import Landau.FoundationsOfAnalysis.ChapterIII.Order

/-!
# Addition of cuts

Source: SRC-000372, Chapter III §3, printed pp. 48–49 (PDF 62–63).
The lower class consists of actual sums of two lower numbers. Downward closure
is proved using Landau's positive scaling construction, Z / (X + Y).
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infixl:65 " +ᵣ " => ChapterII.definition_22
local infixl:70 " *ᵣ " => ChapterII.definition_24

def sumLowerClass (ξ η : Cut) (Z : Rational) : Prop :=
  ∃ X Y, ξ.val X ∧ η.val Y ∧ Z = X +ᵣ Y

/-- Both parts of Theorem 129: the sum class is a cut, and sums of two upper
numbers do not belong to it. -/
theorem theorem_129 (ξ η : Cut) :
    definition_28 (sumLowerClass ξ η) ∧
    (∀ Z, sumLowerClass ξ η Z →
      ¬ ∃ U V, ¬ ξ.val U ∧ ¬ η.val V ∧ Z = U +ᵣ V) := by
  have excluded : ∀ Z, sumLowerClass ξ η Z →
      ¬ ∃ U V, ¬ ξ.val U ∧ ¬ η.val V ∧ Z = U +ᵣ V := by
    rintro Z ⟨X, Y, hX, hY, hZ⟩ ⟨U, V, hU, hV, hUV⟩
    have hXU := ξ.property.2.2.1 X U hX hU
    have hYV := η.property.2.2.1 Y V hY hV
    have hgt := ChapterII.theorem_98 U X V Y
      (ChapterII.theorem_83 hXU) (ChapterII.theorem_83 hYV)
    exact (ChapterII.theorem_81 (U +ᵣ V) (X +ᵣ Y)).2.1 ⟨hUV.symm.trans hZ, hgt⟩
  refine ⟨(Section1.CutCharacterization _).mpr ?_, excluded⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ξ.property.1 with ⟨X, hX⟩
    rcases η.property.1 with ⟨Y, hY⟩
    exact ⟨X +ᵣ Y, X, Y, hX, hY, rfl⟩
  · rcases ξ.property.2.1 with ⟨U, hU⟩
    rcases η.property.2.1 with ⟨V, hV⟩
    exact ⟨U +ᵣ V, fun h => excluded _ h ⟨U, V, hU, hV, rfl⟩⟩
  · rintro S Z ⟨X, Y, hX, hY, rfl⟩ hZ
    let T := ChapterII.definition_27 Z (X +ᵣ Y)
    let one := ChapterII.definition_26 1
    have hsolve : (X +ᵣ Y) *ᵣ T = Z := (ChapterII.rational_division_spec Z (X +ᵣ Y)).1
    have hsmall : T <ᵣ one := by
      apply (ChapterII.theorem_106 T one (X +ᵣ Y)).2.2
      rw [ChapterII.theorem_102 T (X +ᵣ Y), hsolve,
        ChapterII.theorem_102 one (X +ᵣ Y)]
      exact (ChapterII.Section5.RationalMultiplicationByOne (X +ᵣ Y)).symm ▸ hZ
    have shrink (A : Rational) : A *ᵣ T <ᵣ A := by
      have h := (ChapterII.theorem_105 T one A).2.2 hsmall
      rw [ChapterII.theorem_102 T A, ChapterII.theorem_102 one A] at h
      change A *ᵣ T <ᵣ A *ᵣ ChapterII.definition_26 1 at h
      rw [ChapterII.Section5.RationalMultiplicationByOne] at h
      exact h
    refine ⟨X *ᵣ T, Y *ᵣ T, theorem_120 ξ hX (shrink X),
      theorem_120 η hY (shrink Y), ?_⟩
    calc
      Z = (X +ᵣ Y) *ᵣ T := hsolve.symm
      _ = T *ᵣ (X +ᵣ Y) := ChapterII.theorem_102 _ _
      _ = (T *ᵣ X) +ᵣ (T *ᵣ Y) := ChapterII.theorem_104 _ _ _
      _ = (X *ᵣ T) +ᵣ (Y *ᵣ T) := by
        rw [ChapterII.theorem_102 T X, ChapterII.theorem_102 T Y]
  · rintro S ⟨X, Y, hX, hY, rfl⟩
    rcases ((Section1.CutCharacterization _).mp ξ.property).2.2.2 X hX with ⟨X₁, hX₁, hXX₁⟩
    exact ⟨X₁ +ᵣ Y, ⟨X₁, Y, hX₁, hY, rfl⟩,
      (ChapterII.theorem_96 X X₁ Y).2.2 hXX₁⟩
abbrev SumOfLowerNumbersFormsCutAndExcludesUpperSums := theorem_129

/-- Definition 34 selects exactly the cut proved in Theorem 129. -/
def definition_34 (ξ η : Cut) : Cut := ⟨sumLowerClass ξ η, (theorem_129 ξ η).1⟩
abbrev CutAddition := definition_34

local infixl:65 " +𝚌 " => definition_34
local infix:50 " >𝚌 " => definition_30
local infix:50 " <𝚌 " => definition_31
local infix:50 " ≥𝚌 " => definition_32

theorem theorem_130 (ξ η : Cut) : (ξ +𝚌 η) = (η +𝚌 ξ) := by
  apply Subtype.ext
  funext Z
  apply propext
  constructor
  · rintro ⟨X, Y, hX, hY, hZ⟩
    exact ⟨Y, X, hY, hX, hZ.trans (ChapterII.theorem_92 X Y)⟩
  · rintro ⟨Y, X, hY, hX, hZ⟩
    exact ⟨X, Y, hX, hY, hZ.trans (ChapterII.theorem_92 Y X)⟩
abbrev CutAdditionIsCommutative := theorem_130

theorem theorem_131 (ξ η ζ : Cut) : ((ξ +𝚌 η) +𝚌 ζ) = (ξ +𝚌 (η +𝚌 ζ)) := by
  apply Subtype.ext
  funext W
  apply propext
  constructor
  · rintro ⟨S, Z, ⟨X, Y, hX, hY, rfl⟩, hZ, hW⟩
    exact ⟨X, Y +ᵣ Z, hX, ⟨Y, Z, hY, hZ, rfl⟩,
      hW.trans (ChapterII.theorem_93 X Y Z)⟩
  · rintro ⟨X, S, hX, ⟨Y, Z, hY, hZ, rfl⟩, hW⟩
    exact ⟨X +ᵣ Y, Z, ⟨X, Y, hX, hY, rfl⟩, hZ,
      hW.trans (ChapterII.theorem_93 X Y Z).symm⟩
abbrev CutAdditionIsAssociative := theorem_131

/-- Transport the positive-natural successor to rational integer addition. -/
theorem rational_integer_successor (n : ChapterI.Natural) :
    ChapterII.definition_26 (ChapterI.successor n) =
      ChapterII.definition_26 n +ᵣ ChapterII.definition_26 1 := by
  unfold ChapterII.definition_26
  rw [ChapterII.rational_add_ofFraction, ChapterII.rational_eq_iff]
  have h : n + 1 = ChapterI.successor n := by
    apply ChapterI.natural_ext
    rfl
  rw [← h]
  exact ChapterII.theorem_38 (ChapterII.theorem_112 n 1).1

theorem integer_multiple_successor (n : ChapterI.Natural) (A : Rational) :
    ChapterII.definition_26 (ChapterI.successor n) *ᵣ A =
      (ChapterII.definition_26 n *ᵣ A) +ᵣ A := by
  rw [rational_integer_successor, ChapterII.theorem_102 _ A, ChapterII.theorem_104,
    ChapterII.theorem_102 A (ChapterII.definition_26 n),
    ChapterII.Section5.RationalMultiplicationByOne A]

/-- The exact-gap existence used in Theorem 132. If every lower number
remained lower after adding A, positive-natural induction would contradict
the rational Archimedean property. This avoids choosing a least crossing index. -/
theorem cut_gap_exists (ξ : Cut) (A : Rational) :
    ∃ X, ξ.val X ∧ ¬ ξ.val (X +ᵣ A) := by
  classical
  by_cases gap : ∃ X, ξ.val X ∧ ¬ ξ.val (X +ᵣ A)
  · exact gap
  · have closed (X : Rational) (hX : ξ.val X) : ξ.val (X +ᵣ A) := by
      by_cases h : ξ.val (X +ᵣ A)
      · exact h
      · exact False.elim (gap ⟨X, hX, h⟩)
    rcases ξ.property.1 with ⟨X₀, hX₀⟩
    rcases ξ.property.2.1 with ⟨U, hU⟩
    have all_lower : ∀ n : ChapterI.Natural,
        ξ.val (X₀ +ᵣ (ChapterII.definition_26 n *ᵣ A)) := by
      apply ChapterI.axiom_5
      · rw [ChapterII.theorem_102 (ChapterII.definition_26 1) A,
          ChapterII.Section5.RationalMultiplicationByOne A]
        exact closed X₀ hX₀
      · intro n hn
        rw [integer_multiple_successor, ← ChapterII.theorem_93]
        exact closed _ hn
    rcases ChapterII.theorem_115 A U with ⟨n, hn⟩
    have hsum : ChapterII.definition_26 n *ᵣ A <ᵣ
        X₀ +ᵣ (ChapterII.definition_26 n *ᵣ A) := by
      rw [ChapterII.theorem_92 X₀]
      exact ChapterII.theorem_82 (ChapterII.theorem_94 _ _)
    have hu := theorem_119 ξ hU (ChapterII.theorem_83
      (ChapterII.theorem_86 (ChapterII.theorem_82 hn) hsum))
    exact False.elim (hu (all_lower n))

/-- Theorem 132, printed pp. 49–50 (PDF 63–64). The proof of U > X is
included because subtraction of positive rationals has this domain. -/
theorem theorem_132 (A : Rational) (ξ : Cut) :
    ∃ X U, ξ.val X ∧ ¬ ξ.val U ∧
      ∃ h : ChapterII.definition_18 U X, ChapterII.definition_23 U X h = A := by
  rcases cut_gap_exists ξ A with ⟨X, hX, hU⟩
  have h := ChapterII.theorem_94 X A
  exact ⟨X, X +ᵣ A, hX, hU, h,
    ((ChapterII.rational_subtraction_spec (X +ᵣ A) X h).2 A rfl).symm⟩
abbrev CutHasExactRationalGap := theorem_132

theorem theorem_133 (ξ η : Cut) : definition_30 (ξ +𝚌 η) ξ := by
  rcases η.property.1 with ⟨Y, hY⟩
  rcases theorem_132 Y ξ with ⟨X, U, hX, hU, hgt, hdiff⟩
  have he := (ChapterII.rational_subtraction_spec U X hgt).1
  rw [hdiff] at he
  exact ⟨U, ⟨X, Y, hX, hY, he.symm⟩, hU⟩
abbrev CutSumExceedsFirstSummand := theorem_133

theorem theorem_134 {ξ η : Cut} (ζ : Cut) (h : definition_30 ξ η) :
    definition_30 (ξ +𝚌 ζ) (η +𝚌 ζ) := by
  rcases h with ⟨Y, hξY, hηY⟩
  rcases ((Section1.CutCharacterization _).mp ξ.property).2.2.2 Y hξY with ⟨X, hξX, hYX⟩
  have hgt := ChapterII.theorem_83 hYX
  let A := ChapterII.definition_23 X Y hgt
  rcases theorem_132 A ζ with ⟨U, Z, hζU, hζZ, hZU, hgap⟩
  have hYA : Y +ᵣ A = X := (ChapterII.rational_subtraction_spec X Y hgt).1
  have hUA : U +ᵣ A = Z := by
    have he := (ChapterII.rational_subtraction_spec Z U hZU).1
    rw [hgap] at he
    exact he
  have he : Y +ᵣ Z = X +ᵣ U := by
    rw [← hUA, ChapterII.theorem_92 U A, ← ChapterII.theorem_93, hYA]
  refine ⟨X +ᵣ U, ⟨X, U, hξX, hζU, rfl⟩, ?_⟩
  intro hlower
  exact (theorem_129 η ζ).2 _ hlower ⟨Y, Z, hηY, hζZ, he.symm⟩
abbrev CutAdditionPreservesStrictOrder := @theorem_134

theorem theorem_135 (ξ η ζ : Cut) :
    (ξ >𝚌 η → (ξ +𝚌 ζ) >𝚌 (η +𝚌 ζ)) ∧
    (ξ = η → (ξ +𝚌 ζ) = (η +𝚌 ζ)) ∧
    (ξ <𝚌 η → (ξ +𝚌 ζ) <𝚌 (η +𝚌 ζ)) :=
  ⟨theorem_134 ζ, fun h => congrArg (fun κ => κ +𝚌 ζ) h,
    fun h => theorem_121 (theorem_134 ζ (theorem_122 h))⟩
abbrev CutAdditionPreservesComparison := theorem_135

theorem theorem_136 (ξ η ζ : Cut) :
    ((ξ +𝚌 ζ) >𝚌 (η +𝚌 ζ) → ξ >𝚌 η) ∧
    ((ξ +𝚌 ζ) = (η +𝚌 ζ) → ξ = η) ∧
    ((ξ +𝚌 ζ) <𝚌 (η +𝚌 ζ) → ξ <𝚌 η) := by
  have h := theorem_135 ξ η ζ
  have hξη := theorem_123 ξ η
  have hsum := theorem_123 (ξ +𝚌 ζ) (η +𝚌 ζ)
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    rcases hξη.1 with he | hg | hl
    · exact False.elim (hsum.2.1 ⟨h.2.1 he, hs⟩)
    · exact hg
    · exact False.elim (hsum.2.2.2 ⟨hs, h.2.2 hl⟩)
  · intro hs
    rcases hξη.1 with he | hg | hl
    · exact he
    · exact False.elim (hsum.2.1 ⟨hs, h.1 hg⟩)
    · exact False.elim (hsum.2.2.1 ⟨hs, h.2.2 hl⟩)
  · intro hs
    rcases hξη.1 with he | hg | hl
    · exact False.elim (hsum.2.2.1 ⟨h.2.1 he, hs⟩)
    · exact False.elim (hsum.2.2.2 ⟨h.1 hg, hs⟩)
    · exact hl
abbrev CutAdditionReflectsComparison := theorem_136

theorem theorem_137 {ξ η ζ υ : Cut} (hξη : ξ >𝚌 η) (hζυ : ζ >𝚌 υ) :
    (ξ +𝚌 ζ) >𝚌 (η +𝚌 υ) := by
  have h₁ := theorem_134 ζ hξη
  have h₂ := theorem_134 η hζυ
  rw [theorem_130 ζ η, theorem_130 υ η] at h₂
  exact theorem_122 (theorem_126 (theorem_121 h₂) (theorem_121 h₁))
abbrev CutAdditionPreservesTwoStrictInequalities := @theorem_137

theorem theorem_138 {ξ η ζ υ : Cut}
    (h : (ξ ≥𝚌 η ∧ ζ >𝚌 υ) ∨ (ξ >𝚌 η ∧ ζ ≥𝚌 υ)) :
    (ξ +𝚌 ζ) >𝚌 (η +𝚌 υ) := by
  rcases h with ⟨hξη, hζυ⟩ | ⟨hξη, hζυ⟩
  · rcases hξη with hξη | hξη
    · exact theorem_137 hξη hζυ
    · rw [hξη, theorem_130 η ζ, theorem_130 η υ]
      exact theorem_134 η hζυ
  · rcases hζυ with hζυ | hζυ
    · exact theorem_137 hξη hζυ
    · rw [hζυ]
      exact theorem_134 υ hξη
abbrev CutAdditionPreservesMixedInequalities := @theorem_138

theorem theorem_139 {ξ η ζ υ : Cut} (hξη : ξ ≥𝚌 η) (hζυ : ζ ≥𝚌 υ) :
    (ξ +𝚌 ζ) ≥𝚌 (η +𝚌 υ) := by
  rcases hξη with hξη | hξη
  · exact Or.inl (theorem_138 (Or.inr ⟨hξη, hζυ⟩))
  · rcases hζυ with hζυ | hζυ
    · exact Or.inl (theorem_138 (Or.inl ⟨Or.inr hξη, hζυ⟩))
    · exact Or.inr (by rw [hξη, hζυ])
abbrev CutAdditionPreservesNonStrictOrder := @theorem_139

end Landau.FoundationsOfAnalysis.ChapterIII
