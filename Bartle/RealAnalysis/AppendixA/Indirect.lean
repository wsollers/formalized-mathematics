import Bartle.RealAnalysis.AppendixA.Direct
import Bartle.RealAnalysis.Chapter02.Order

/-! Appendix A: contraposition and contradiction. -/
namespace Bartle.RealAnalysis.AppendixA

theorem p353_l47 (n : ℤ) : ¬Even n ↔ Odd n := Int.not_even_iff_odd

theorem theorem_a_2 (n : ℤ) : Even (n ^ 2) → Even n := by
  apply (p349_l07 (Even (n^2)) (Even n)).mpr
  intro h
  exact (p353_l47 _).mpr (theorem_a_1 n ((p353_l47 n).mp h))

theorem p353_l52 {α : Type*} (P : α → Prop) (Q : Prop) :
    ((∀ x, P x) → Q) ↔ (¬Q → ∃ x, ¬P x) := by
  rw [p349_l07, p351_l14]

theorem theorem_a_3 (a : ℝ) (ha : 0 ≤ a) :
    (∀ ε : ℝ, 0 < ε → 0 ≤ a ∧ a < ε) → a = 0 := by
  apply (p353_l52 (fun ε : ℝ => 0 < ε → 0 ≤ a ∧ a < ε) (a = 0)).mpr
  intro ne
  have pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ne)
  have half := (Chapter02.p038_l54 a pos).2.1
  exact ⟨a / 2, fun h => lt_asymm half.2 (h half.1).2⟩

theorem theorem_a_4 (m n : ℕ+) :
    20 ≤ (m : ℕ) + (n : ℕ) → 10 ≤ (m : ℕ) ∨ 10 ≤ (n : ℕ) := by
  apply (p349_l07 (20 ≤ (m:ℕ)+(n:ℕ)) (10 ≤ (m:ℕ) ∨ 10 ≤ (n:ℕ))).mpr
  intro h
  obtain ⟨hm, hn⟩ := (p348_l11 _ _).mp h
  have small : (m : ℕ) + (n : ℕ) < 10 + 10 :=
    add_lt_add (lt_of_not_ge hm) (lt_of_not_ge hn)
  exact small.not_ge

theorem p354_l14 (P Q C : Prop) (hc : ¬C) :
    (P ∧ ¬Q → C) ↔ (P → Q) :=
  ⟨fun h => (p348_l50 P Q).mpr (fun pair => hc (h pair)),
    fun h pair => (pair.2 (h pair.1)).elim⟩

theorem p354_l15 : ¬((1 : ℝ) = 0) := Chapter02.theorem_2_1_8_b.ne'

theorem theorem_a_5 (a : ℝ) : 0 < a → 0 < 1 / a := by
  apply (p354_l14 (0 < a) (0 < 1/a) ((1 : ℝ) ≤ 0) Chapter02.theorem_2_1_8_b.not_ge).mp
  rintro ⟨ha, h⟩
  have bad : a * (1 / a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp h)
  simpa only [one_div, mul_inv_cancel₀ ha.ne'] using bad

abbrev IntegerParityNegation := @p353_l47
abbrev EvenSquareForcesEvenInteger := @theorem_a_2
abbrev ContraposeUniversalHypothesis := @p353_l52
abbrev HalfToleranceContrapositive := @theorem_a_3
abbrev TwentyForcesTen := @theorem_a_4
abbrev RefutationCriterion := @p354_l14
abbrev OneEqualsZeroContradiction := @p354_l15
abbrev PositiveReciprocalByContradiction := @theorem_a_5

end Bartle.RealAnalysis.AppendixA
