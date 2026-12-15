import Tao.Analysis1.AppendixA.Connectives
import Mathlib.Tactic.Ring

/-! §A.2. Implication is evaluated at a fixed assignment, not as a causal relation. -/

namespace Tao.Analysis1.AppendixA

variable (X Y : Prop)

theorem p329_l22 : ((X → Y) ↔ ¬X ∨ Y) ∧ (X → ((X → Y) ↔ Y)) ∧
    (¬X → (X → Y) ∧ (X → ¬Y)) :=
  ⟨imp_iff_not_or, fun x => ⟨fun f => f x, fun y _ => y⟩,
    fun nx => ⟨fun x => (nx x).elim, fun x => (nx x).elim⟩⟩

abbrev ImplicationTruthTable := p329_l22

theorem examples_A_2_1 (x : ℤ) : x = 2 → x ^ 2 = 4 := by
  rintro rfl
  norm_num

abbrev IntegerSquareImplication := examples_A_2_1

theorem examples_A_2_1_instances :
    (((2 : ℤ) = 2 → (2 : ℤ) ^ 2 = 4) ∧ (2 : ℤ) = 2 ∧ (2 : ℤ) ^ 2 = 4) ∧
    (((3 : ℤ) = 2 → (3 : ℤ) ^ 2 = 4) ∧ (3 : ℤ) ≠ 2 ∧ (3 : ℤ) ^ 2 ≠ 4) ∧
    (((-2 : ℤ) = 2 → (-2 : ℤ) ^ 2 = 4) ∧ (-2 : ℤ) ≠ 2 ∧ (-2 : ℤ) ^ 2 = 4) :=
  ⟨⟨examples_A_2_1 2, rfl, by decide⟩, ⟨examples_A_2_1 3, by decide, by decide⟩,
    ⟨examples_A_2_1 (-2), by decide, by decide⟩⟩

abbrev ActualAndVacuousInstances := examples_A_2_1_instances

theorem p330_l15 : (¬(X → Y) ↔ X ∧ ¬Y) ∧ ¬(2 + 2 = 4 → 4 + 4 = 2) :=
  ⟨Classical.not_imp, fun h => (by decide : 4 + 4 ≠ 2) (h rfl)⟩

abbrev RefuteImplication := p330_l15

theorem p330_l21 : ((X → Y) ↔ X ≤ Y) ∧ ((X ↔ Y) ↔ X = Y) :=
  ⟨Iff.rfl, ⟨propext, iff_of_eq⟩⟩

abbrev TruthOrder := p330_l21

theorem p330_l26 (wishes fly left arrived : Prop) (nw : ¬wishes)
    (onTime : left → arrived) (absent : ¬arrived) :
    (wishes → fly) ∧ ¬left :=
  ⟨fun w => (nw w).elim, fun l => absent (onTime l)⟩

abbrev VacuousSpeechAndAbsence := p330_l26

theorem p331_l05 (capital : Prop) :
    ((1 + 1 = 2 → capital) ↔ capital) ∧ (2 + 2 = 3 → capital) :=
  ⟨(p329_l22 (1 + 1 = 2) capital).2.1 rfl, fun h => ((by decide : 2 + 2 ≠ 3) h).elim⟩

abbrev UnrelatedConsequent := p331_l05

theorem p331_l17 (H : Prop) : (H ∧ X → Y) ↔ (H → X → Y) :=
  ⟨fun f h x => f ⟨h, x⟩, fun f hx => f hx.1 hx.2⟩

abbrev DischargeTemporaryHypothesis := p331_l17

theorem p331_l22 : (2 : ℤ) + 2 ≠ 5 ∧ (4 : ℤ) ≠ 10 - 4 := by decide

abbrev BothArithmeticClausesFalse := p331_l22

theorem proposition_A_2_2 : (2 : ℤ) + 2 = 5 → (4 : ℤ) = 10 - 4 := by
  intro h
  have twice : (4 : ℤ) + 4 = 10 := congrArg (fun t : ℤ => 2 * t) h
  exact eq_sub_of_add_eq twice

abbrev DoubleThenSubtract := proposition_A_2_2

theorem p331_l28 : ∃ A B : Prop, (B → A) ∧ ¬(A → B) :=
  ⟨True, False, fun _ => trivial, fun h => h trivial⟩

abbrev ReversingProofIsInvalid := p331_l28

theorem proposition_A_2_3 (x : ℝ) (h : 2 * x + 3 = 7) : x = 2 := by
  have : 2 * x = 4 := by linarith
  linarith

abbrev SolveLinearPremise := proposition_A_2_3

theorem p331_l32 (x : ℝ) (h : x = 2) : 2 * x + 3 = 7 := by
  have : 2 * x = 4 := by rw [h]; norm_num
  rw [this]
  norm_num

abbrev ReversedProofShowsConverse := p331_l32

theorem p332_l06 (n m : ℤ) : (Even n → Even (n * m)) ∧
    (Odd n → Even (n + 1) ∧ Even (n * (n + 1))) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k * m, add_mul _ _ _⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k + 1, by ring⟩, ⟨(2 * k + 1) * (k + 1), by ring⟩⟩

abbrev TwoParityBranches := p332_l06

theorem theorem_A_2_4 (n : ℤ) : Even (n * (n + 1)) := by
  rcases Int.even_or_odd n with he | ho
  · exact (p332_l06 n (n + 1)).1 he
  · exact ((p332_l06 n (n + 1)).2 ho).2

abbrev ConsecutiveProductEven := theorem_A_2_4

theorem p332_l10 (n : ℤ) :
    (Even n → Even (n * (n + 1))) ∧ (Odd n → Even (n * (n + 1))) ∧
    Xor (¬Even n) (¬Odd n) := by
  obtain ⟨he, ho⟩ := p332_l06 n (n + 1)
  refine ⟨he, fun h => (ho h).2, ?_⟩
  exact xor_not_not.mpr (Int.even_xor_odd n)

abbrev ExactlyOneVacuousBranch := p332_l10

def largeInteger : ℤ := (253 + 142) * 123 - (423 + 198) ^ 342 + 538 - 213

theorem corollary_A_2_5 : Even (largeInteger * (largeInteger + 1)) :=
  theorem_A_2_4 largeInteger

abbrev LargeProductWithoutParityTest := corollary_A_2_5

theorem p332_l20 : Odd largeInteger ∧ Even (largeInteger * (largeInteger + 1)) := by
  have oddPower : Odd ((423 + 198 : ℤ) ^ 342) := Int.odd_pow.mpr (.inl (by decide))
  have oddFirst : Odd ((253 + 142 : ℤ) * 123) := by decide
  have h : Odd largeInteger := by
    unfold largeInteger
    rw [Int.odd_sub, Int.odd_add, Int.odd_sub, ← Int.not_odd_iff_even,
      ← Int.not_odd_iff_even, ← Int.not_odd_iff_even]
    simp only [oddFirst, oddPower, show ¬Odd (538 : ℤ) by decide,
      show Odd (213 : ℤ) by decide] <;> tauto
  exact ⟨h, ((p332_l06 largeInteger 0).2 h).2⟩

abbrev LargeProductByOddBranch := p332_l20

theorem p332_l34 : ((-2 : ℤ) = 2 → (-2 : ℤ) ^ 2 = 4) ∧
    ¬((-2 : ℤ) ^ 2 = 4 → (-2 : ℤ) = 2) :=
  ⟨examples_A_2_1 (-2), fun h => examples_A_2_1_instances.2.2.2.1
    (h examples_A_2_1_instances.2.2.2.2)⟩

abbrev SquareConverseFails := p332_l34

theorem p332_l40 (x : ℝ) : x = 2 ↔ 2 * x = 4 := by
  constructor <;> intro h <;> linarith

abbrev DoublingCharacterizesTwo := p332_l40

theorem p333_l06 : (3 = 2 → 6 = 4) ∧ 3 ≠ 2 ∧ 6 ≠ 4 :=
  ⟨fun h => congrArg (fun t : ℕ => 2 * t) h, by decide, by decide⟩

abbrev FalseDoublingInstance := p333_l06

theorem p333_l11 : ((-2 : ℤ) = 2 → (-2 : ℤ) ^ 2 = 4) ∧
    ¬((-2 : ℤ) ≠ 2 → (-2 : ℤ) ^ 2 ≠ 4) :=
  ⟨p332_l34.1, fun f => p332_l34.2 (not_imp_not.mp f)⟩

abbrev SquareInverseFails := p333_l11

theorem p333_l20 (x : ℤ) : ((X → Y) ↔ (¬Y → ¬X)) ∧ (x ^ 2 ≠ 4 → x ≠ 2) :=
  ⟨not_imp_not.symm, fun h e => h (examples_A_2_1 x e)⟩

abbrev ContrapositiveAndSquare := p333_l20

theorem p333_l29 : ((X → Y) → ¬Y → ¬X) ∧ ((X → Y ∧ ¬Y) → ¬X) :=
  ⟨fun f ny x => ny (f x), fun f x => (f x).2 (f x).1⟩

abbrev Reductio := p333_l29

theorem p333_l40 (x : ℝ) (hx : 0 < x) (h : x < Real.pi / 2) :
    0 < Real.sin x ∧ Real.sin x < 1 := by
  have h0 : -(Real.pi / 2) ≤ 0 := by linarith [Real.pi_pos]
  have a := Real.sin_lt_sin_of_lt_of_le_pi_div_two h0 h.le hx
  have b := Real.sin_lt_sin_of_lt_of_le_pi_div_two (h0.trans hx.le) le_rfl h
  rw [Real.sin_zero] at a
  rw [Real.sin_pi_div_two] at b
  exact ⟨a, b⟩

abbrev SineBetweenEndpointValues := p333_l40

theorem proposition_A_2_6 (x : ℝ) (hx : 0 < x) (h : Real.sin x = 1) :
    Real.pi / 2 ≤ x := by
  apply le_of_not_gt
  intro small
  exact (p333_l40 x hx small).2.ne h

abbrev PositiveSineOneLowerBound := proposition_A_2_6

theorem p334_l10 (x : ℝ) : (¬2 ≤ x ↔ x < 2) ∧ (¬x < 2 ↔ 2 ≤ x) :=
  ⟨not_le, not_lt⟩

abbrev ComplementaryComparisons := p334_l10

theorem p334_l23 (x y : ℝ) (h : x = 3 ∧ y = 5) : x + y = 8 := by
  rw [h.1, h.2]
  norm_num

abbrev SymbolicAdditionExample := p334_l23

end Tao.Analysis1.AppendixA
