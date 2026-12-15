import Tao.Analysis1.AppendixA.Statements
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Tauto

/-! §A.1. Truth conditions and comparisons of logical strength. -/

namespace Tao.Analysis1.AppendixA

variable (X Y Z : Prop)

abbrev p326_l25 := And

abbrev Conjunction := p326_l25

theorem p326_l27 :
    ((2 + 2 = 4) ∧ (3 + 3 = 6)) ∧ ¬(2 + 2 = 4 ∧ 3 + 3 = 5) ∧
    (2 + 2 = 4 ∧ 2 + 2 = 4) ∧ (X ∧ X ↔ X) :=
  ⟨by decide, by decide, by decide, and_self_iff⟩

abbrev ConjunctionExamples := p326_l27

abbrev p326_l33 := And

abbrev ContrastiveBut := p326_l33

abbrev p326_l39 := Or

abbrev InclusiveDisjunction := p326_l39

theorem p326_l40 :
    (2 + 2 = 4 ∨ 3 + 3 = 5) ∧ ¬(2 + 2 = 5 ∨ 3 + 3 = 5) ∧
    (2 + 2 = 4 ∨ 3 + 3 = 6) ∧ (X ∧ Y → X ∨ Y) ∧
    ∃ A B : Prop, (A ∨ B) ∧ ¬(A ∧ B) :=
  ⟨by decide, by decide, by decide, fun h => .inl h.1, True, False, .inl trivial, fun h => h.2⟩

abbrev DisjunctionExamples := p326_l40

theorem p327_l04 :
    (X → X ∨ Y) ∧ (Y → X ∨ Y) ∧ (2 + 2 = 4 ∨ 2353 + 5931 = 7284) ∧
    (2 + 2 = 4 ∨ 2 + 2 = 4) ∧ (X ∨ X ↔ X) :=
  ⟨Or.inl, Or.inr, .inl rfl, .inl rfl, or_self_iff⟩

abbrev OneSideSuffices := p327_l04

theorem p327_l10 : ((X ∨ Y) ∧ ¬(X ∧ Y)) ↔ Xor X Y :=
  (xor_iff_or_and_not_and X Y).symm

abbrev ExclusiveDisjunctionBridge := p327_l10

abbrev p327_l14 := Not

abbrev Negation := p327_l14

theorem p327_l16 : (¬(2 + 2 = 5) ↔ 2 + 2 ≠ 5) ∧ 2 + 2 ≠ 5 :=
  ⟨Iff.rfl, example_A_1_1.2⟩

abbrev NegatedEquation := p327_l16

theorem p327_l19 : (¬(X ∧ Y) ↔ ¬X ∨ ¬Y) ∧
    ∃ hair eyes : Prop, ¬(hair ∧ eyes) ∧ ¬(¬hair ∧ ¬eyes) :=
  ⟨not_and_or, True, False, fun h => h.2, fun h => h.1 trivial⟩

abbrev NegateBothFeatures := p327_l19

theorem p327_l23 (x : ℤ) :
    (¬(Even x ∧ 0 ≤ x) ↔ Odd x ∨ x < 0) ∧
    (¬(Even (1 : ℤ) ∧ 0 ≤ (1 : ℤ)) ∧ ¬(Odd (1 : ℤ) ∧ (1 : ℤ) < 0)) ∧
    (¬(Even (-1 : ℤ) ∧ 0 ≤ (-1 : ℤ)) ∧ ¬Xor (Odd (-1 : ℤ)) ((-1 : ℤ) < 0)) := by
  rw [not_and_or, Int.not_even_iff_odd, not_le]
  exact ⟨Iff.rfl, by decide, by rw [xor_def]; decide⟩

abbrev OddOrNegativeInclusively := p327_l23

theorem p327_l25 {α : Type*} [LinearOrder α] (a b x : α) :
    (¬(a ≤ x ∧ x ≤ b) ↔ x < a ∨ b < x) ∧
    ∃ y : ℝ, ¬(2 ≤ y ∧ y ≤ 6) ∧ ¬(y < 2 ∧ 6 < y) ∧ ¬(2 < y ∧ 6 < y) := by
  refine ⟨by rw [not_and_or, not_le, not_le], 1, ?_⟩
  norm_num

abbrev OutsideClosedInterval := @p327_l25

theorem p327_l28 : ¬(X ∨ Y) ↔ ¬X ∧ ¬Y := not_or

abbrev NeitherHairColor := p327_l28

theorem p327_l31 (x : ℝ) : ¬(1 ≤ x ∨ x ≤ -1) ↔ -1 < x ∧ x < 1 := by
  rw [p327_l28, not_le, not_le, and_comm]

abbrev BetweenSignedUnits := p327_l31

theorem p327_l33 (x : ℤ) :
    (¬(Even x ∨ Odd x) ↔ ¬Even x ∧ ¬Odd x) ∧ ¬(¬Even x ∧ ¬Odd x) :=
  ⟨p327_l28 _ _, fun h => (p327_l28 _ _).mpr h (Int.even_or_odd x)⟩

abbrev ImpossibleParityNegation := p327_l33

theorem p327_l40 (C : Prop) (cover : X ∨ Y ∨ Z)
    (xy : ¬(X ∧ Y)) (xz : ¬(X ∧ Z)) (yz : ¬(Y ∧ Z))
    (u : X → C) (v : Y → C) (w : Z → C) :
    C ∧ ((X ∧ ¬Y ∧ ¬Z) ∨ (¬X ∧ Y ∧ ¬Z) ∨ (¬X ∧ ¬Y ∧ Z)) := by
  rcases cover with x | y | z
  · exact ⟨u x, .inl ⟨x, fun y => xy ⟨x, y⟩, fun z => xz ⟨x, z⟩⟩⟩
  · exact ⟨v y, .inr (.inl ⟨fun x => xy ⟨x, y⟩, y, fun z => yz ⟨y, z⟩⟩)⟩
  · exact ⟨w z, .inr (.inr ⟨fun x => xz ⟨x, z⟩, fun y => yz ⟨y, z⟩, z⟩)⟩

abbrev ThreeExclusiveCases := p327_l40

theorem p328_l07 (x : ℤ) : ¬Xor (¬Odd x) (¬3 ≤ x) ↔ (Odd x ↔ 3 ≤ x) :=
  (not_xor _ _).trans not_iff_not

abbrev NestedNegationExample := p328_l07

theorem p328_l16 : (X ↔ Y) ↔ (X → Y) ∧ (Y → X) :=
  iff_iff_implies_and_implies

abbrev TwoDirections := p328_l16

theorem p328_l21 (x : ℝ) : x = 3 ↔ 2 * x = 6 := by constructor <;> intro h <;> linarith

abbrev DoubleEqualsSix := p328_l21

theorem p328_l24 : (∀ x : ℝ, x = 3 → x ^ 2 = 9) ∧
    ((-3 : ℝ) ^ 2 = 9 ∧ (-3 : ℝ) ≠ 3) ∧ ¬∀ x : ℝ, x = 3 ↔ x ^ 2 = 9 := by
  refine ⟨by rintro x rfl; norm_num, ⟨by norm_num, by norm_num⟩, fun h => ?_⟩
  have bad := (h (-3)).mpr (by norm_num)
  norm_num at bad

abbrev SquareNineLosesSign := p328_l24

theorem p328_l28 : ((X ↔ Y) ↔ (¬X ↔ ¬Y)) ∧
    (¬X → ¬Y → (X ↔ Y)) ∧ (2 + 2 = 5 ↔ 4 + 4 = 10) :=
  ⟨not_iff_not.symm, fun nx ny => ⟨fun x => (nx x).elim, fun y => (ny y).elim⟩, by decide⟩

abbrev EqualFalsity := p328_l28

def allAlike (P Q R : Prop) : Prop := (P ↔ Q) ∧ (Q ↔ R) ∧ (R ↔ P)

theorem p328_l34 : allAlike X Y Z ↔
    ((X ∨ Y ∨ Z) → X ∧ Y ∧ Z) ∧ ((¬X ∨ ¬Y ∨ ¬Z) → ¬X ∧ ¬Y ∧ ¬Z) := by
  unfold allAlike
  tauto

abbrev ThreeWayEquivalence := p328_l34

theorem exercise_A_1_1 : ¬((X ∨ Y) ∧ ¬(X ∧ Y)) ↔ (X ↔ Y) :=
  (p327_l10 X Y).not.trans (not_xor X Y)

abbrev NegateExactlyOne := exercise_A_1_1

theorem exercise_A_1_2 : ¬(X ↔ Y) ↔ (X ∧ ¬Y) ∨ (Y ∧ ¬X) :=
  (xor_iff_not_iff X Y).symm.trans xor_def

abbrev NegateEquivalence := exercise_A_1_2

theorem exercise_A_1_3 (h : X → Y) (k : ¬X → ¬Y) : X ↔ Y :=
  ⟨h, not_imp_not.mp k⟩

abbrev PreserveTruthAndFalsity := exercise_A_1_3

theorem exercise_A_1_4 : ∃ A B : Prop, (A → B) ∧ (¬B → ¬A) ∧ ¬(A ↔ B) :=
  ⟨False, True, fun _ => trivial, fun _ => id, fun h => h.mpr trivial⟩

abbrev ContrapositiveAddsNoConverse := exercise_A_1_4

theorem exercise_A_1_5 (h : X ↔ Y) (k : Y ↔ Z) : allAlike X Y Z :=
  ⟨h, k, (h.trans k).symm⟩

abbrev TwoLinksSuffice := exercise_A_1_5

theorem exercise_A_1_6 (f : X → Y) (g : Y → Z) (h : Z → X) : allAlike X Y Z :=
  exercise_A_1_5 X Y Z ⟨f, h ∘ g⟩ ⟨g, f ∘ h⟩

abbrev CycleSuffices := exercise_A_1_6

end Tao.Analysis1.AppendixA
