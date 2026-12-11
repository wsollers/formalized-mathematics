import Landau.FoundationsOfAnalysis.ChapterIII.SquareRoots

/-!
# An irrational positive cut

Source: SRC-000372, Chapter III §5, printed pp. 67–68 (PDF 81–82).
We use parity descent on the positive denominator to exclude a rational square
root of two. This replaces the book's subtraction descent, while keeping its
fraction classes, positive domain, and constructed square-root witness.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

/-- Definition 42: an irrational number is a cut which is not rational. -/
def definition_42 (ξ : Cut) : Prop := ¬definition_39 ξ
abbrev IsIrrationalCut := definition_42

/-- Arithmetic descent used only to exclude a positive rational square root of two. -/
theorem nat_square_ne_twice_square (y : Nat) :
    ∀ x : Nat, 0 < y → x * x ≠ 2 * (y * y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hy he
    have hxmod : x % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · exact h
      · have hm := congrArg (fun n => n % 2) he
        simp [Nat.mul_mod, h] at hm
    let a := x / 2
    have hx : x = 2 * a := by omega
    have hexpand : (2 * a) * (2 * a) = 2 * (2 * (a * a)) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [hx, hexpand] at he
    have hsmall : y * y = 2 * (a * a) := by omega
    have ha : 0 < a := by
      have hyy := Nat.mul_pos hy hy
      by_cases hp : 0 < a
      · exact hp
      · have hz : a = 0 := by omega
        simp [hz] at hsmall
        omega
    have hay : a < y := by
      by_cases hp : a < y
      · exact hp
      · have hya : y ≤ a := by omega
        have hsq := Nat.mul_le_mul hya hya
        have haa := Nat.mul_pos ha ha
        omega
    exact ih a hay y ha hsmall

/-- Theorem 162: the square root of the positive integer two is irrational. -/
theorem theorem_162 : ∃ ξ : Cut, definition_42 ξ := by
  let two := ChapterI.successor (1 : ChapterI.Natural)
  rcases theorem_161 (definition_41 (ChapterII.definition_26 two)) with ⟨ξ, hξ, _⟩
  refine ⟨ξ, ?_⟩
  rintro ⟨R, hR⟩
  subst ξ
  have he : ChapterII.definition_24 R R = ChapterII.definition_26 two := by
    apply (theorem_154 _ _).2.1.mpr
    rw [rationalCut_mul]
    exact hξ
  rcases ChapterII.rational_cases R with ⟨⟨x, y⟩, rfl⟩
  rw [ChapterII.rational_mul_ofFraction] at he
  have hn := (ChapterII.rational_eq_iff _ _).mp he
  have hv := congrArg ChapterI.Natural.val hn
  change (x.val * x.val) * 1 = (1 + 1) * (y.val * y.val) at hv
  simp only [Nat.mul_one] at hv
  exact nat_square_ne_twice_square y.val x.val y.positive hv
abbrev IrrationalCutExists := theorem_162

end Landau.FoundationsOfAnalysis.ChapterIII

