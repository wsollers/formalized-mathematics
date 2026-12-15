import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Introduction and §A.1. The domain of an expression is distinct from its value. -/

namespace Tao.Analysis1.AppendixA

theorem p322_l16 (H : Prop) (line : ℕ → Prop) (n : ℕ) (given : H)
    (step : ∀ i ≤ n, H → (∀ j < i, line j) → line i) : line n := by
  suffices ∀ i ≤ n, line i from this n le_rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    exact step i hi given (fun j hj => ih j hj (hj.le.trans hi))

abbrev SoundFiniteArgument := p322_l16

abbrev p323_l22 := Prop

abbrev Statement := p323_l22

theorem example_A_1_1 : (2 : ℕ) + 2 = 4 ∧ 2 + 2 ≠ 5 := by decide

abbrev TrueAndFalseSums := example_A_1_1

-- A small fragment for the displayed strings, not a parser for Lean.
inductive Token where
  | num (n : ℕ)
  | plus | minus | times | eqSign

open Token

def expressionValue : List Token → Option ℕ
  | [num a, plus, num b] => some (a + b)
  | [num a, plus, num b, times, num c] => some (a + b * c)
  | _ => none

def sentenceValue (s : List Token) : Option Prop :=
  match s.reverse with
  | num z :: eqSign :: t => (expressionValue t.reverse).map (fun x => x = z)
  | _ => none

theorem p323_l30 :
    sentenceValue [eqSign, num 2, plus, plus, num 4, eqSign, minus, eqSign, num 2] = none ∧
    sentenceValue [num 2, plus, num 2, eqSign, num 4] = some (2 + 2 = 4) ∧
    sentenceValue [num 2, plus, num 2, eqSign, num 5] = some (2 + 2 = 5) :=
  ⟨rfl, rfl, rfl⟩

abbrev MalformedVersusFalse := p323_l30

theorem p323_l38 (P : Prop) : P ∨ ¬P := Classical.em P

abbrev ClosedBivalence := p323_l38

noncomputable def quotient? (x y : ℝ) : Option ℝ :=
  if y = 0 then none else some (x / y)

theorem p324_l04 (x y z : ℝ) :
    ((quotient? 0 0).map (fun t => t = 1)) = none ∧
    ((quotient? x y).map (fun t => t = z) = some (x / y = z) ↔ y ≠ 0) := by
  by_cases h : y = 0 <;> simp [quotient?, h]

abbrev DivisionSentenceDomain := p324_l04

theorem p324_l09 :
    (0 : ℝ) * 0 = 0 * 1 ∧ (0 : ℝ) ≠ 1 ∧
    ∀ a b c : ℝ, a ≠ 0 → a * b = a * c → b = c :=
  ⟨by simp, zero_ne_one, fun _ _ _ h => mul_left_cancel₀ h⟩

abbrev MissingCancellationPremise := p324_l09

theorem p324_l29 {α : Type*} (P : α → Prop) (x y : α) (h : x = y) :
    Xor (P x) (¬P x) ∧ (P x ↔ P y) := by
  subst y
  exact ⟨(xor_iff_or_and_not_and _ _).mpr ⟨p323_l38 _, fun a => a.2 a.1⟩, Iff.rfl⟩

abbrev TruthAtFixedAssignment := @p324_l29

theorem p324_l35 (P : Prop) : (¬¬P ↔ P) ∧ (¬P ↔ (P → False)) :=
  ⟨not_not, Iff.rfl⟩

abbrev ClassicalRefutation := p324_l35

theorem remark_A_1_2 :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t ≠ 0 ∧ t ≠ 1 ∧ 1 - t = t := by
  constructor
  · rintro t ⟨lo, hi⟩
    constructor <;> linarith
  · exact ⟨1 / 2, by constructor <;> norm_num, by norm_num, by norm_num, by norm_num⟩

abbrev IntermediateTruthGrade := remark_A_1_2

theorem p325_l18 :
    (2 : ℕ) = 2 ∧ (4 : ℕ) ≤ 4 ∧ (4 : ℕ) = 4 ∧
    (∀ m n : ℕ, m = n → m ≤ n) ∧ (∃ m n : ℕ, m ≤ n ∧ m ≠ n) :=
  ⟨rfl, le_rfl, rfl, fun _ _ h => h.le, 0, 1, by decide, by decide⟩

abbrev EqualityGivesMoreThanOrder := p325_l18

theorem p325_l24 : Real.pi ≠ 22 / 7 ∧ |Real.pi - 22 / 7| < 1 / 500 := by
  constructor
  · exact ne_of_lt (by linarith [Real.pi_lt_d4])
  · rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

abbrev PiApproximationNotEquality := p325_l24

theorem p325_l37 :
    let s := [num 2, plus, num 3, times, num 5]
    expressionValue s = some 17 ∧ sentenceValue s = none ∧
    expressionValue (s ++ [eqSign, num 17]) = none ∧
    sentenceValue (s ++ [eqSign, num 17]) = some (17 = 17) :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev ValueVersusAssertion := p325_l37

inductive Shape where
  | vector (n : ℕ)
  | matrix (m n : ℕ)
  deriving DecidableEq

def sumShape (a b : Shape) : Option Shape := if a = b then some a else none

theorem p326_l11 (m n : ℕ) :
    (quotient? 3 0).map (fun t => 2 + t) = none ∧
    sumShape (.vector n) (.matrix m n) = none ∧
    ¬∃ t : ℝ, Real.sin t = 2 := by
  refine ⟨by simp [quotient?], by simp [sumShape], ?_⟩
  rintro ⟨t, ht⟩
  linarith [Real.sin_le_one t]

abbrev UndefinedExpressionExamples := p326_l11

theorem p326_l15 : ¬Nat.Prime (30 + 5) ∧ (30 : ℕ) + 5 ≤ 42 - 7 := by decide

abbrev PropertyAndRelationExamples := p326_l15

end Tao.Analysis1.AppendixA
