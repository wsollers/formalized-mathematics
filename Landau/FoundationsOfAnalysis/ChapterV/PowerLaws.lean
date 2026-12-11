import Landau.FoundationsOfAnalysis.ChapterV.Powers

/-!
# Laws of integer exponents

Source: SRC-000372, Chapter V §9, printed pp. 128–130 (PDF 142–144).
All power expressions retain Definition 71's domain evidence. For a nonzero
base, expressing an integer power as a quotient of two natural powers reduces
mixed-sign exponent arithmetic to the previously proved quotient laws.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

theorem naturalPower_add (z : ComplexNumber) (a b : Nat) :
    naturalPower z (a + b) = definition_63 (naturalPower z a) (naturalPower z b) := by
  induction b with
  | zero => exact (theorem_222 _).symm
  | succ b ih =>
    change definition_63 (naturalPower z (a + b)) z =
      definition_63 (naturalPower z a) (definition_63 (naturalPower z b) z)
    rw [ih, theorem_226]

theorem complex_divide_by_one (z : ComplexNumber) :
    definition_64 z definition_59 complex_one_ne_zero = z := by
  apply Eq.symm
  apply (complex_division_spec _ _ _).2
  rw [theorem_220, theorem_222]

theorem integerPower_as_quotient (z : ComplexNumber) (hz : z ≠ definition_58) (m : Int) :
    definition_71 z m (Or.inr hz) =
      definition_64 (naturalPower z m.toNat) (naturalPower z (-m).toNat)
        (naturalPower_ne_zero z hz _) := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Int.toNat_neg_natCast]
    exact (complex_divide_by_one _).symm
  | negSucc n => rfl

theorem integerPower_nonnegative (z : ComplexNumber) (m : Int)
    (h : PowerDomain z m) (hm : 0 ≤ m) : definition_71 z m h = naturalPower z m.toNat := by
  cases m with
  | ofNat n => rfl
  | negSucc n => omega

theorem addPower_domain_left {z : ComplexNumber} {m n : Int}
    (h : (0 < m ∧ 0 < n) ∨ z ≠ definition_58) : PowerDomain z m :=
  h.elim (fun h => Or.inl h.1) Or.inr

theorem addPower_domain_right {z : ComplexNumber} {m n : Int}
    (h : (0 < m ∧ 0 < n) ∨ z ≠ definition_58) : PowerDomain z n :=
  h.elim (fun h => Or.inl h.2) Or.inr

theorem addPower_domain_sum {z : ComplexNumber} {m n : Int}
    (h : (0 < m ∧ 0 < n) ∨ z ≠ definition_58) : PowerDomain z (m + n) :=
  h.elim (fun h => Or.inl (by omega)) Or.inr

theorem theorem_294 (z : ComplexNumber) (m n : Int)
    (h : (0 < m ∧ 0 < n) ∨ z ≠ definition_58) :
    definition_63 (definition_71 z m (addPower_domain_left h))
      (definition_71 z n (addPower_domain_right h)) =
      definition_71 z (m + n) (addPower_domain_sum h) := by
  by_cases hz : z = definition_58
  · have hp : 0 < m ∧ 0 < n := h.elim id (fun h => False.elim (h hz))
    rw [integerPower_nonnegative _ _ _ (by omega),
      integerPower_nonnegative _ _ _ (by omega), integerPower_nonnegative _ _ _ (by omega)]
    rw [← naturalPower_add]
    congr 1
    omega
  · rw [integerPower_as_quotient z hz m, integerPower_as_quotient z hz n,
      integerPower_as_quotient z hz (m + n), theorem_247]
    apply (theorem_252 _ _ _ _ _ _).mpr
    rw [← naturalPower_add, ← naturalPower_add, ← naturalPower_add, ← naturalPower_add]
    congr 1
    omega
abbrev MultiplicationOfIntegerPowersAddsExponents := theorem_294

theorem theorem_295 (z : ComplexNumber) (hz : z ≠ definition_58) (m n : Int) :
    definition_64 (definition_71 z m (Or.inr hz)) (definition_71 z n (Or.inr hz))
      (theorem_290 z hz n) = definition_71 z (m - n) (Or.inr hz) := by
  apply Eq.symm
  apply (complex_division_spec _ _ _).2
  rw [theorem_294 z n (m - n) (Or.inr hz)]
  have he : n + (m - n) = m := by omega
  simp only [he]
abbrev DivisionOfIntegerPowersSubtractsExponents := theorem_295

theorem theorem_296 (z : ComplexNumber) (hz : z ≠ definition_58) (m : Int) :
    definition_64 definition_59 (definition_71 z m (Or.inr hz)) (theorem_290 z hz m) =
      definition_71 z (-m) (Or.inr hz) := by
  have he := theorem_295 z hz 0 m
  have hz0 : definition_71 z 0 (Or.inr hz) = definition_59 := rfl
  rw [hz0, Int.zero_sub] at he
  exact he
abbrev ReciprocalOfIntegerPowerNegatesExponent := theorem_296

theorem naturalPower_nested (z : ComplexNumber) (a b : Nat) :
    naturalPower (naturalPower z a) b = naturalPower z (a * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [naturalPower, ih, Nat.mul_succ, naturalPower_add]

theorem integerPower_naturalPower (z : ComplexNumber) (hz : z ≠ definition_58) (m : Int) (n : Nat) :
    naturalPower (definition_71 z m (Or.inr hz)) n = definition_71 z (m * (n : Int)) (Or.inr hz) := by
  induction n with
  | zero => simp only [Int.natCast_zero, Int.mul_zero]; rfl
  | succ n ih =>
    change definition_63 (naturalPower (definition_71 z m (Or.inr hz)) n)
      (definition_71 z m (Or.inr hz)) = _
    rw [ih, theorem_294 z _ _ (Or.inr hz)]
    have he : m * (n : Int) + m = m * ((n + 1 : Nat) : Int) := by
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    simp only [he]

theorem nestedPower_domain {z : ComplexNumber} {m n : Int}
    (h : (0 < m ∧ 0 < n) ∨ z ≠ definition_58) :
    PowerDomain (definition_71 z m (addPower_domain_left h)) n := by
  rcases h with h | hz
  · exact Or.inl h.2
  · exact Or.inr (theorem_290 z hz m)

theorem multipliedPower_domain {z : ComplexNumber} {m n : Int}
    (h : (0 < m ∧ 0 < n) ∨ z ≠ definition_58) : PowerDomain z (m * n) := by
  rcases h with h | hz
  · exact Or.inl (Int.mul_pos h.1 h.2)
  · exact Or.inr hz

theorem theorem_297 (z : ComplexNumber) (m n : Int)
    (h : (0 < m ∧ 0 < n) ∨ z ≠ definition_58) :
    definition_71 (definition_71 z m (addPower_domain_left h)) n (nestedPower_domain h) =
      definition_71 z (m * n) (multipliedPower_domain h) := by
  by_cases hz : z = definition_58
  · have hp : 0 < m ∧ 0 < n := h.elim id (fun h => False.elim (h hz))
    rw [integerPower_nonnegative _ n _ (by omega),
      integerPower_nonnegative _ m _ (by omega),
      integerPower_nonnegative _ (m * n) _ (Int.le_of_lt (Int.mul_pos hp.1 hp.2)),
      naturalPower_nested, Int.toNat_mul (by omega) (by omega)]
  · cases n with
    | ofNat n => exact integerPower_naturalPower z hz m n
    | negSucc n =>
      change definition_64 definition_59
        (naturalPower (definition_71 z m (Or.inr hz)) (n + 1))
        (naturalPower_ne_zero _ (theorem_290 z hz m) (n + 1)) = _
      simp only [integerPower_naturalPower z hz m (n + 1)]
      have he := theorem_296 z hz (m * ((n + 1 : Nat) : Int))
      simpa only [Int.negSucc_eq, Int.natCast_succ, Int.mul_neg] using he
abbrev IntegerPowerOfIntegerPowerMultipliesExponents := theorem_297

end Landau.FoundationsOfAnalysis.ChapterV
