import Bruckner.ElementaryRealAnalysis.AppendixA.FunctionsDomains
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# §2.3 · Decimal diagonalization (PDF 61–62, Note 14)

The first digit is indexed by zero. Two different digit streams can name
one real, so differing in a digit is conclusive only after ruling out carries.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Real (digits ofDigits)

theorem note_2_3_6_i (x : ℝ) (hx : x ∈ Set.Ioo 0 1) :
    ofDigits (digits x 10) = x := by
  exact Real.ofDigits_digits (by decide) ⟨hx.1.le, hx.2⟩

abbrev UnitIntervalDecimal := note_2_3_6_i

private theorem decimalHead (d : ℕ → Fin 10) :
    10 * ofDigits d = (d 0).val + ofDigits (fun i => d (i + 1)) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits d 1
  norm_num [Real.ofDigitsTerm] at h
  linarith

private theorem decimalEndpoints (d : ℕ → Fin 10) (i : ℕ) :
    (ofDigits d = 0 → d i = 0) ∧ (ofDigits d = 1 → d i = 9) := by
  induction i generalizing d with
  | zero =>
    have h := decimalHead d
    have ha := Real.ofDigits_nonneg (fun i => d (i + 1))
    have hb := Real.ofDigits_le_one (fun i => d (i + 1))
    have hc : ((d 0).val : ℝ) ≤ 9 := by
      exact_mod_cast (show (d 0).val ≤ 9 from Nat.le_of_lt_succ (d 0).isLt)
    have hd : (0 : ℝ) ≤ (d 0).val := Nat.cast_nonneg _
    constructor
    · intro hz
      apply Fin.ext
      change (d 0).val = 0
      exact_mod_cast (show ((d 0).val : ℝ) = 0 by linarith)
    · intro ho
      apply Fin.ext
      change (d 0).val = 9
      exact_mod_cast (show ((d 0).val : ℝ) = 9 by linarith)
  | succ i ih =>
    have h := decimalHead d
    have ha := Real.ofDigits_nonneg (fun i => d (i + 1))
    have hb := Real.ofDigits_le_one (fun i => d (i + 1))
    have hc : ((d 0).val : ℝ) ≤ 9 := by
      exact_mod_cast (show (d 0).val ≤ 9 from Nat.le_of_lt_succ (d 0).isLt)
    have hd : (0 : ℝ) ≤ (d 0).val := Nat.cast_nonneg _
    exact ⟨fun hz => (ih (fun j => d (j + 1))).1 (by linarith),
      fun ho => (ih (fun j => d (j + 1))).2 (by linarith)⟩

private theorem decimalCarry (a b : ℕ → Fin 10) (he : ofDigits a = ofDigits b)
    (hlt : a 0 < b 0) : ∀ i : ℕ, a (i + 1) = 9 ∧ b (i + 1) = 0 := by
  have hgap : ((a 0).val : ℝ) + 1 ≤ (b 0).val := by
    exact_mod_cast (show (a 0).val + 1 ≤ (b 0).val from hlt)
  have ha := decimalHead a
  have hb := decimalHead b
  have h₁ := Real.ofDigits_le_one (fun i => a (i + 1))
  have h₂ := Real.ofDigits_nonneg (fun i => b (i + 1))
  intro i
  exact ⟨(decimalEndpoints (fun j => a (j + 1)) i).2 (by linarith),
    (decimalEndpoints (fun j => b (j + 1)) i).1 (by linarith)⟩

theorem note_2_3_6_ii (a b : ℕ → Fin 10) (he : ofDigits a = ofDigits b) :
    a = b ∨ ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k ≠ b k ∧
      ((∀ i : ℕ, a (i + 1 + k) = 9 ∧ b (i + 1 + k) = 0) ∨
       (∀ i : ℕ, b (i + 1 + k) = 9 ∧ a (i + 1 + k) = 0)) := by
  classical
  by_cases hab : a = b
  · exact Or.inl hab
  have hd : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
  let k := Nat.find hd
  have hk : a k ≠ b k := Nat.find_spec hd
  have hp : ∀ i < k, a i = b i := fun _ hi => not_not.mp (Nat.find_min hd hi)
  refine Or.inr ⟨k, hp, hk, ?_⟩
  have hs : ∑ i ∈ Finset.range k, Real.ofDigitsTerm a i =
      ∑ i ∈ Finset.range k, Real.ofDigitsTerm b i := by
    exact Finset.sum_congr rfl (fun i hi => by
      simp only [Real.ofDigitsTerm, hp i (Finset.mem_range.mp hi)])
  rw [Real.ofDigits_eq_sum_add_ofDigits a k, Real.ofDigits_eq_sum_add_ofDigits b k, hs] at he
  have ht : ofDigits (fun i => a (i + k)) = ofDigits (fun i => b (i + k)) :=
    mul_left_cancel₀ (by positivity : (((10 : ℕ) : ℝ) ^ k)⁻¹ ≠ 0) (add_left_cancel he)
  rcases lt_or_gt_of_ne hk with h | h
  · exact Or.inl (decimalCarry _ _ ht (by simpa using h))
  · exact Or.inr (decimalCarry _ _ ht.symm (by simpa using h))

abbrev DecimalUniquenessExceptCarries := note_2_3_6_ii

theorem note_2_3_6_half :
    ofDigits (fun i => if i = 0 then (5 : Fin 10) else 0) = 1 / 2 ∧
    ofDigits (fun i => if i = 0 then (4 : Fin 10) else 9) = 1 / 2 := by
  exact AppendixA.note_387

abbrev HalfDecimalCarryExample := note_2_3_6_half

theorem note_2_3_6_iii (d : ℕ → Fin 10) (hd : ∀ i, d i = 5 ∨ d i = 6) :
    ofDigits d ∈ Set.Ioo 0 1 ∧ digits (ofDigits d) 10 = d := by
  have h₀ (i : ℕ) : d i ≠ 0 := by rcases hd i with h | h <;> rw [h] <;> decide
  have h₉ (i : ℕ) : d i ≠ 9 := by rcases hd i with h | h <;> rw [h] <;> decide
  have hx : ofDigits d ∈ Set.Ioo 0 1 := by
    refine ⟨(Real.ofDigits_nonneg d).lt_of_ne ?_, (Real.ofDigits_le_one d).lt_of_ne ?_⟩
    · exact fun h => h₀ 0 ((decimalEndpoints d 0).1 h.symm)
    · exact fun h => h₉ 0 ((decimalEndpoints d 0).2 h)
  refine ⟨hx, ?_⟩
  rcases note_2_3_6_ii _ _ (note_2_3_6_i _ hx) with h | ⟨k, _, _, h | h⟩
  · exact h
  · exact (h₀ _ (h 0).2).elim
  · exact (h₉ _ (h 0).1).elim

abbrev DecimalOfFivesAndSixes := note_2_3_6_iii

theorem exercise_2_3_6 (x : ℝ) (d : ℕ → Fin 10) (hd : ∀ i, d i = 5 ∨ d i = 6)
    (k : ℕ) (hne : d k ≠ digits x 10 k) : ofDigits d ≠ x := by
  intro he
  subst x
  exact hne (congrFun (note_2_3_6_iii d hd).2.symm k)

abbrev SafeDigitDisagreement := exercise_2_3_6

theorem p061_l16 (x : ℕ → ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, c ∉ Set.range x := by
  let d (i : ℕ) : Fin 10 := if digits (x i) 10 i = 5 then 6 else 5
  have hd (i : ℕ) : d i = 5 ∨ d i = 6 := by
    unfold d
    split <;> simp
  refine ⟨ofDigits d, (note_2_3_6_iii d hd).1, ?_⟩
  rintro ⟨i, hi⟩
  refine exercise_2_3_6 (x i) d hd i ?_ hi.symm
  unfold d
  by_cases h : digits (x i) 10 i = 5
  · rw [if_pos h, h]; decide
  · rw [if_neg h]; exact Ne.symm h

abbrev CantorDecimalDiagonal := p061_l16

theorem exercise_2_3_2 (x : ℕ → ℝ) (c : ℝ) :
    ∃ d ∈ Set.Ioo (0 : ℝ) 1, d ≠ c ∧ d ∉ Set.range x := by
  let y : ℕ → ℝ
    | 0 => c
    | n + 1 => x n
  obtain ⟨d, hd, h⟩ := p061_l16 y
  refine ⟨d, hd, fun he => h ⟨0, he.symm⟩, ?_⟩
  rintro ⟨i, hi⟩
  exact h ⟨i + 1, hi⟩

abbrev DiagonalAfterPrepending := exercise_2_3_2

end Bruckner.ElementaryRealAnalysis.Chapter02
