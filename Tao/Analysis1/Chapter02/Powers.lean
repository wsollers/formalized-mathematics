import Tao.Analysis1.Chapter02.Multiplication

/-! §2.3. Powers, including zero to the zeroth power, and the square of a sum. -/

namespace Tao.Analysis1.Chapter02

def definition_2_3_11 (m n : ℕ) : ℕ :=
  RecursiveSequence 1 (fun _ x => x * m) n

abbrev PowerByMultiplying := definition_2_3_11

theorem p049_l08 (m n : ℕ) :
    PowerByMultiplying m 0 = 1 ∧ PowerByMultiplying 0 0 = 1 ∧
    PowerByMultiplying m n.succ = PowerByMultiplying m n * m := ⟨rfl, rfl, rfl⟩

abbrev PowerRecursion := p049_l08

theorem definition_2_3_11_eq (m n : ℕ) : PowerByMultiplying m n = m ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun x => x * m) ih).trans (Nat.pow_succ m n).symm

abbrev RepeatedMultiplicationEqualsNatPow := definition_2_3_11_eq

theorem example_2_3_12_one (x : ℕ) : PowerByMultiplying x 1 = x := by
  change 1 * x = x
  exact (p047_l05 0 x).2.trans
    ((congrArg (fun y => y + x) (p047_l05 0 x).1).trans (p041_l41 0 x).1)

abbrev FirstPower := example_2_3_12_one

theorem example_2_3_12_two (x : ℕ) : PowerByMultiplying x 2 = x * x :=
  congrArg (fun y => y * x) (example_2_3_12_one x)

abbrev SecondPower := example_2_3_12_two

theorem example_2_3_12_three (x : ℕ) : PowerByMultiplying x 3 = x * x * x :=
  congrArg (fun y => y * x) (example_2_3_12_two x)

abbrev ThirdPower := example_2_3_12_three

theorem example_2_3_12_all (x n : ℕ) : Generated (PowerByMultiplying x n) := by
  induction n with
  | zero => exact axiom_2_2 0 axiom_2_1
  | succ n _ =>
    have h := p047_l07 (PowerByMultiplying x n) x
    rw [definition_2_3_1_eq] at h
    exact h

abbrev AllNaturalPowersDefined := example_2_3_12_all

theorem p033_l14 : (5 : ℕ) ^ 3 = 5 * 5 * 5 :=
  (definition_2_3_11_eq 5 3).symm.trans (example_2_3_12_three 5)

abbrev FiveCubed := p033_l14

theorem p033_l15 : (5 : ℕ) * 3 = 5 + 5 + 5 :=
  (lemma_2_3_2 5 3).trans (definition_2_3_1_eq 3 5).symm

abbrev FiveTimesThree := p033_l15

theorem p033_l20 : (5 : ℕ) + 3 = Nat.succ (Nat.succ (Nat.succ 5)) :=
  (proposition_2_2_4 5 3).trans ((definition_2_2_1_eq 3 5).symm.trans p041_l16)

abbrev FivePlusThree := p033_l20

theorem exercise_2_3_4 (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  have square (x : ℕ) : x ^ 2 = x * x :=
    (definition_2_3_11_eq x 2).symm.trans (example_2_3_12_two x)
  have twice (x : ℕ) : 2 * x = x + x := by
    have h : 1 * x = x := example_2_3_12_one x
    exact (p047_l05 1 x).2.trans (congrArg (fun y => y + x) h)
  calc
    (a + b) ^ 2 = (a + b) * (a + b) := square _
    _ = (a * a + a * b) + (b * a + b * b) := by
      rw [proposition_2_3_4_right, proposition_2_3_4_left, proposition_2_3_4_left]
    _ = a * a + (a * b + a * b) + b * b := by
      rw [lemma_2_3_2 b a, ← proposition_2_2_5 (a * a + a * b), proposition_2_2_5 (a * a)]
    _ = a ^ 2 + 2 * a * b + b ^ 2 := by
      rw [square a, square b, proposition_2_3_5 2 a b, twice]

abbrev SquareOfSum := exercise_2_3_4

theorem p036_l33 (n : ℕ) : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
  have one (x : ℕ) : x * 1 = x := (lemma_2_3_2 x 1).trans (example_2_3_12_one x)
  rw [exercise_2_3_4, one (2 * n), ← definition_2_3_11_eq 1 2,
    example_2_3_12_two, one 1]

abbrev SquareOfSuccessor := p036_l33

end Tao.Analysis1.Chapter02
