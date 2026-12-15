import Tao.Analysis1.Chapter02.Peano

/-! §2.2 through Lemma 2.2.10. Recurse on the *left* summand. -/

namespace Tao.Analysis1.Chapter02

def definition_2_2_1 (n m : ℕ) : ℕ :=
  RecursiveSequence m (fun _ => Nat.succ) n

abbrev AddByCounting := definition_2_2_1

theorem p041_l16 : AddByCounting 3 5 = Nat.succ (Nat.succ (Nat.succ 5)) := rfl

abbrev AddThreeToFive := p041_l16

theorem p041_l23 (n m : ℕ) :
    AddByCounting 0 m = m ∧ AddByCounting n.succ m = (AddByCounting n m).succ :=
  ⟨rfl, rfl⟩

abbrev AdditionRecursion := p041_l23

theorem p041_l27 (m : ℕ) :
    AddByCounting 1 m = m.succ ∧ AddByCounting 2 m = m.succ.succ ∧ AddByCounting 2 3 = 5 :=
  ⟨rfl, rfl, rfl⟩

abbrev FirstSums := p041_l27

theorem p041_l30 (m : ℕ) :
    ∃! a : ℕ → ℕ, a 0 = m ∧ ∀ n : ℕ, a n.succ = (a n).succ :=
  proposition_2_1_16 m (fun _ => Nat.succ)

abbrev UniqueAdditionSequence := p041_l30

theorem p041_l34 : AddByCounting 3 5 = 8 ∧ AddByCounting 5 3 = 8 := ⟨rfl, rfl⟩

abbrev TwoWaysToCountEight := p041_l34

theorem p041_l38 (n m : ℕ) : Generated (AddByCounting n m) := by
  induction n with
  | zero => exact p036_l21 m
  | succ n ih => exact axiom_2_2 _ ih

abbrev AdditionClosed := p041_l38

theorem lemma_2_2_2 (n : ℕ) : AddByCounting n 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

abbrev CountZeroOnRight := lemma_2_2_2

theorem lemma_2_2_3 (n m : ℕ) :
    AddByCounting n m.succ = (AddByCounting n m).succ := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

abbrev CountSuccessorOnRight := lemma_2_2_3

theorem p043_l04 (n : ℕ) : n.succ = AddByCounting n 1 :=
  ((lemma_2_2_3 n 0).trans (congrArg Nat.succ (lemma_2_2_2 n))).symm

abbrev SuccessorIsAddingOne := p043_l04

-- Only the defining reductions of Nat.add on its right input are needed here.
theorem definition_2_2_1_eq (n m : ℕ) : AddByCounting n m = n + m := by
  induction m with
  | zero => exact lemma_2_2_2 n
  | succ m ih => exact (lemma_2_2_3 n m).trans (congrArg Nat.succ ih)

abbrev CountingEqualsNatAdd := definition_2_2_1_eq

theorem p041_l41 (n m : ℕ) : 0 + m = m ∧ n.succ + m = (n + m).succ :=
  ⟨(definition_2_2_1_eq 0 m).symm,
    (definition_2_2_1_eq n.succ m).symm.trans (congrArg Nat.succ (definition_2_2_1_eq n m))⟩

abbrev LeftAdditionEquations := p041_l41

theorem proposition_2_2_4 (n m : ℕ) : n + m = m + n := by
  induction n with
  | zero => exact (p041_l41 0 m).1
  | succ n ih => exact (p041_l41 n m).2.trans (congrArg Nat.succ ih)

abbrev AdditionCommutative := proposition_2_2_4

theorem p031_l13 (a b : ℕ) : AddByCounting a b = AddByCounting b a := by
  rw [definition_2_2_1_eq, definition_2_2_1_eq, proposition_2_2_4]

abbrev CountingOrderIndependent := p031_l13

theorem exercise_2_2_1 (a b c : ℕ) : (a + b) + c = a + (b + c) := by
  induction a with
  | zero => rw [(p041_l41 0 b).1, (p041_l41 0 (b + c)).1]
  | succ a ih =>
    rw [(p041_l41 a b).2, (p041_l41 (a + b) c).2, ih, (p041_l41 a (b + c)).2]

abbrev AssociateByInduction := exercise_2_2_1

theorem proposition_2_2_5 (a b c : ℕ) : (a + b) + c = a + (b + c) :=
  exercise_2_2_1 a b c

abbrev AdditionAssociative := proposition_2_2_5

theorem proposition_2_2_6 (a b c : ℕ) : a + b = a + c → b = c := by
  induction a with
  | zero => rw [(p041_l41 0 b).1, (p041_l41 0 c).1]; exact id
  | succ a ih =>
    rw [(p041_l41 a b).2, (p041_l41 a c).2]
    exact fun e => ih (axiom_2_4 e)

abbrev CancelCommonSummand := proposition_2_2_6

theorem p043_l29 (a b : ℕ) : ∃! c : ℕ, a + c = a + b :=
  ⟨b, rfl, fun c h => proposition_2_2_6 a c b h⟩

abbrev UniqueMissingSummand := p043_l29

def definition_2_2_7 (n : ℕ) : Prop := n ≠ 0

abbrev Positive := definition_2_2_7

theorem proposition_2_2_8 (a b : ℕ) (ha : Positive a) :
    Positive (a + b) ∧ Positive (b + a) := by
  have h : Positive (a + b) := by
    induction b with
    | zero => exact ha
    | succ b _ => exact axiom_2_3 (a + b)
  exact ⟨h, (proposition_2_2_4 a b) ▸ h⟩

abbrev PositiveSummandGivesPositiveSum := proposition_2_2_8

theorem corollary_2_2_9 (a b : ℕ) (e : a + b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · by_contra ha
    exact (proposition_2_2_8 a b ha).1 e
  · by_contra hb
    exact (proposition_2_2_8 b a hb).2 e

abbrev ZeroSumHasZeroSummands := corollary_2_2_9

theorem exercise_2_2_2 (a : ℕ) : Positive a → ∃! b : ℕ, b.succ = a := by
  induction a with
  | zero => exact fun h => (h rfl).elim
  | succ a _ => exact fun _ => ⟨a, rfl, fun _ e => axiom_2_4 e⟩

abbrev PredecessorByInduction := exercise_2_2_2

theorem lemma_2_2_10 (a : ℕ) (ha : Positive a) : ∃! b : ℕ, b.succ = a :=
  exercise_2_2_2 a ha

abbrev UniquePositivePredecessor := lemma_2_2_10

end Tao.Analysis1.Chapter02
