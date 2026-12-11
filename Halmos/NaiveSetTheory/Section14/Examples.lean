import Halmos.NaiveSetTheory.Section14.Bounds
import Mathlib.Data.Prod.Lex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

/-! The dyadic, lexicographic, and coordinatewise orders on natural pairs. -/
namespace Halmos.NaiveSetTheory.Section14

abbrev prose_candidate_P065L037 (p q : ℕ × ℕ) :=
  (2 * p.1 + 1) * 2 ^ q.2 ≤ (2 * q.1 + 1) * 2 ^ p.2
abbrev DyadicPairOrder := prose_candidate_P065L037
abbrev notation_P065L038 (p : ℕ × ℕ) : ℚ := (2 * (p.1 : ℚ) + 1) / 2 ^ p.2
abbrev DyadicFractionInterpretation := notation_P065L038
theorem DyadicComparisonBridge (p q : ℕ × ℕ) :
    DyadicPairOrder p q ↔ DyadicFractionInterpretation p ≤ DyadicFractionInterpretation q := by
  unfold DyadicPairOrder prose_candidate_P065L037 DyadicFractionInterpretation notation_P065L038
  rw [div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  norm_cast

theorem DyadicNumeratorDenominatorUnique (a b x y : ℕ)
    (h : (2 * a + 1) * 2 ^ y = (2 * x + 1) * 2 ^ b) : a = x ∧ b = y := by
  have ha : 2 * a + 1 ≠ 0 := by omega
  have hx : 2 * x + 1 ≠ 0 := by omega
  have hodd (n : ℕ) : padicValNat 2 (2 * n + 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    omega
  have he := congrArg (padicValNat 2) h
  rw [padicValNat.mul ha (pow_ne_zero _ (by decide)),
    padicValNat.mul hx (pow_ne_zero _ (by decide)),
    hodd a, hodd x, padicValNat.prime_pow, padicValNat.prime_pow, zero_add, zero_add] at he
  subst y
  have he' := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) b) h
  exact ⟨by omega,rfl⟩
theorem theorem_P065L034 : IsPartialOrder (ℕ × ℕ) DyadicPairOrder := by
  apply (PartialOrderBridge _).mpr
  refine ⟨fun p => le_rfl, ?_, ?_⟩
  · intro p q hpq hqp
    obtain ⟨ha,hb⟩ := DyadicNumeratorDenominatorUnique p.1 p.2 q.1 q.2 (le_antisymm hpq hqp)
    exact Prod.ext ha hb
  · intro p q r hpq hqr
    exact (DyadicComparisonBridge p r).mpr
      (le_trans ((DyadicComparisonBridge p q).mp hpq) ((DyadicComparisonBridge q r).mp hqr))
abbrev DyadicPairOrderIsPartial := theorem_P065L034

abbrev prose_candidate_P066L007 (p q : ℕ × ℕ) := toLex p ≤ toLex q
abbrev LexicographicNaturalPairOrder := prose_candidate_P066L007
theorem LexicographicNaturalPairBridge (p q : ℕ × ℕ) :
    LexicographicNaturalPairOrder p q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 :=
  Prod.Lex.toLex_le_toLex
theorem theorem_P066L010 : IsPartialOrder (ℕ × ℕ) LexicographicNaturalPairOrder := by
  apply (PartialOrderBridge _).mpr
  refine ⟨fun _ => le_rfl, ?_, fun _ _ _ h h' => le_trans h h'⟩
  intro p q h h'
  exact congrArg ofLex (le_antisymm (show toLex p ≤ toLex q from h) h')
abbrev LexicographicNaturalPairOrderIsPartial := theorem_P066L010
abbrev prose_candidate_P066L011 : (ℕ × ℕ) → (ℕ × ℕ) → Prop := (· ≤ ·)
abbrev CoordinatewiseNaturalPairOrder := prose_candidate_P066L011
theorem CoordinatewiseNaturalPairBridge (p q : ℕ × ℕ) :
    CoordinatewiseNaturalPairOrder p q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := Iff.rfl
theorem theorem_P066L011O02 : IsPartialOrder (ℕ × ℕ) CoordinatewiseNaturalPairOrder := inferInstance
abbrev CoordinatewiseNaturalPairOrderIsPartial := theorem_P066L011O02

end Halmos.NaiveSetTheory.Section14
