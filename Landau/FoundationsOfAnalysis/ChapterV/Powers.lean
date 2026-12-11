import Landau.FoundationsOfAnalysis.ChapterV.FiniteAbsoluteValues

/-!
# Integer powers

Source: SRC-000372, Chapter V §9, printed pp. 126–127 (PDF 140–141).
Definition 71 requires its exact domain: either a positive exponent or a
nonzero base. In particular, neither zero to the zeroth power nor zero to a
negative power is supplied. The internal natural recursion is proved to agree
with Definition 69 on every positive exponent.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

theorem complex_one_ne_zero : definition_59 ≠ definition_58 := by
  intro h
  have he := congrArg Prod.fst h
  cases he

noncomputable def naturalPower (z : ComplexNumber) : Nat → ComplexNumber
  | 0 => definition_59
  | n + 1 => definition_63 (naturalPower z n) z

theorem naturalPower_one (z : ComplexNumber) : naturalPower z 1 = z := by
  change definition_63 definition_59 z = z
  rw [theorem_220, theorem_222]

theorem naturalPower_prefix (z : ComplexNumber) (n : Nat) :
    naturalPower z (n + 1) = foldNatural .multiplication (fun _ => z) n := by
  induction n with
  | zero => exact naturalPower_one z
  | succ n ih => change definition_63 (naturalPower z (n + 1)) z = _; rw [ih]; rfl

theorem naturalPower_is_finiteProduct (z : ComplexNumber) (x : ChapterI.Natural) :
    naturalPower z x.val = definition_69 x .multiplication (fun _ => z) := by
  rw [finiteFold_eq_foldNatural _ _ _ (fun _ => z) (fun _ => rfl)]
  have hx : x.val = (x.val - 1) + 1 := by have := x.positive; omega
  rw [hx, naturalPower_prefix]
  congr 1

theorem naturalPower_ne_zero (z : ComplexNumber) (hz : z ≠ definition_58) (n : Nat) :
    naturalPower z n ≠ definition_58 := by
  induction n with
  | zero => exact complex_one_ne_zero
  | succ n ih => exact complex_product_ne_zero ih hz

def PowerDomain (z : ComplexNumber) (m : Int) : Prop := 0 < m ∨ z ≠ definition_58

theorem powerDomain_negative {z : ComplexNumber} (n : Nat) (h : PowerDomain z (Int.negSucc n)) :
    z ≠ definition_58 := by
  rcases h with h | h
  · omega
  · exact h

noncomputable def definition_71 (z : ComplexNumber) (m : Int) (h : PowerDomain z m) : ComplexNumber :=
  match m with
  | .ofNat n => naturalPower z n
  | .negSucc n => definition_64 definition_59 (naturalPower z (n + 1))
      (naturalPower_ne_zero z (powerDomain_negative n h) (n + 1))
noncomputable abbrev IntegerPower := definition_71

theorem theorem_290 (z : ComplexNumber) (hz : z ≠ definition_58) (m : Int) :
    definition_71 z m (Or.inr hz) ≠ definition_58 := by
  cases m with
  | ofNat n => exact naturalPower_ne_zero z hz n
  | negSucc n => exact complex_quotient_ne_zero _ _ complex_one_ne_zero (naturalPower_ne_zero z hz (n + 1))
abbrev IntegerPowerOfNonzeroBaseIsNonzero := theorem_290

theorem theorem_291 (z : ComplexNumber) : definition_71 z 1 (Or.inl (by decide)) = z :=
  naturalPower_one z
abbrev IntegerPowerWithExponentOne := theorem_291

theorem naturalPower_mul (z w : ComplexNumber) (n : Nat) :
    naturalPower (definition_63 z w) n = definition_63 (naturalPower z n) (naturalPower w n) := by
  induction n with
  | zero => exact (theorem_222 _).symm
  | succ n ih =>
    simp only [naturalPower, ih]
    exact arithmeticOperation_interchange .multiplication _ _ _ _

theorem productPower_domain {z w : ComplexNumber} {m : Int}
    (h : 0 < m ∨ (z ≠ definition_58 ∧ w ≠ definition_58)) : PowerDomain (definition_63 z w) m := by
  rcases h with h | ⟨hz, hw⟩
  · exact Or.inl h
  · exact Or.inr (complex_product_ne_zero hz hw)

theorem factorPower_domain_left {z w : ComplexNumber} {m : Int}
    (h : 0 < m ∨ (z ≠ definition_58 ∧ w ≠ definition_58)) : PowerDomain z m :=
  h.elim Or.inl (fun h => Or.inr h.1)

theorem factorPower_domain_right {z w : ComplexNumber} {m : Int}
    (h : 0 < m ∨ (z ≠ definition_58 ∧ w ≠ definition_58)) : PowerDomain w m :=
  h.elim Or.inl (fun h => Or.inr h.2)

theorem theorem_292 (z w : ComplexNumber) (m : Int)
    (h : 0 < m ∨ (z ≠ definition_58 ∧ w ≠ definition_58)) :
    definition_71 (definition_63 z w) m (productPower_domain h) =
      definition_63 (definition_71 z m (factorPower_domain_left h))
        (definition_71 w m (factorPower_domain_right h)) := by
  cases m with
  | ofNat n => exact naturalPower_mul z w n
  | negSucc n =>
    simp only [definition_71]
    rw [theorem_247, theorem_222]
    simp only [naturalPower_mul]
abbrev IntegerPowerPreservesMultiplication := theorem_292

theorem theorem_293 (m : Int) :
    definition_71 definition_59 m (Or.inr complex_one_ne_zero) = definition_59 := by
  have he := theorem_292 definition_59 definition_59 m (Or.inr ⟨complex_one_ne_zero, complex_one_ne_zero⟩)
  simp only [theorem_222] at he
  apply complex_mul_left_cancel _ (theorem_290 _ complex_one_ne_zero m)
  rw [theorem_222]
  exact he.symm
abbrev IntegerPowerOfOneIsOne := theorem_293

namespace Section9

/-- Exponent letters denote signed integers, printed p. 126 (PDF 140, line 7). -/
def unnumbered_convention_p140_l007_o01 := Int
abbrev SignedIntegerExponents := unnumbered_convention_p140_l007_o01

/-- The excluded cases stated immediately after Definition 71. -/
theorem unnumbered_supporting_result_p140_l020_o01 (z : ComplexNumber) (m : Int) :
    PowerDomain z m ↔ ¬ (z = definition_58 ∧ m ≤ 0) := by
  classical
  constructor
  · rintro (hm | hz) ⟨hz0, hm0⟩
    · omega
    · exact hz hz0
  · intro h
    by_cases hm : 0 < m
    · exact Or.inl hm
    · exact Or.inr (fun hz => h ⟨hz, by omega⟩)
abbrev IntegerPowerDomainExcludesExactlyNonpositivePowersOfZero := unnumbered_supporting_result_p140_l020_o01

/-- For a negative exponent, its absolute value is its negation. -/
theorem unnumbered_supporting_result_p140_l023_o01 (z : ComplexNumber)
    (hz : z ≠ definition_58) (m : Int) (hm : m < 0) :
    definition_71 z (-m) (Or.inl (by omega)) ≠ definition_58 := theorem_290 z hz (-m)
abbrev NegativePowerDenominatorIsNonzero := unnumbered_supporting_result_p140_l023_o01

/-- The preliminary domain remark before the proof of Theorem 292. -/
theorem unnumbered_supporting_result_p141_l015_o01 (z w : ComplexNumber) (m : Int)
    (h : 0 < m ∨ (z ≠ definition_58 ∧ w ≠ definition_58)) :
    PowerDomain (definition_63 z w) m ∧ PowerDomain z m ∧ PowerDomain w m ∧
      (m ≤ 0 → definition_63 z w ≠ definition_58) := by
  refine ⟨productPower_domain h, factorPower_domain_left h, factorPower_domain_right h, ?_⟩
  intro hm
  rcases h with hp | ⟨hz, hw⟩
  · omega
  · exact complex_product_ne_zero hz hw
abbrev ProductPowerExpressionsAreDefined := unnumbered_supporting_result_p141_l015_o01

end Section9

end Landau.FoundationsOfAnalysis.ChapterV
