import Tao.Analysis1.Chapter02.Multiplication
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §4.1. Build the ring on pairs first. No subtraction occurs in the equivalence
relation, the substitution proofs or the ring calculations. -/

namespace Tao.Analysis1.Chapter04

theorem p091_l05 : ¬ ∃ n : ℕ, n + 5 = 3 := by omega

abbrev NaturalDifferenceObstruction := p091_l05

def definition_4_1_1_rel (x y : ℕ × ℕ) : Prop := x.1 + y.2 = y.1 + x.2

abbrev SameDifference := definition_4_1_1_rel

theorem exercise_4_1_1 (x y : ℕ × ℕ) :
    SameDifference x x ∧ (SameDifference x y → SameDifference y x) :=
  ⟨rfl, fun h => Eq.symm h⟩

abbrev DifferenceReflexiveSymmetric := exercise_4_1_1

theorem p092_l28 (x y z : ℕ × ℕ) (h : SameDifference x y) (k : SameDifference y z) :
    SameDifference x z := by
  unfold SameDifference definition_4_1_1_rel at *
  apply Chapter02.proposition_2_2_6 (y.1 + y.2)
  calc
    _ = (x.1 + y.2) + (y.1 + z.2) := by ring
    _ = (y.1 + x.2) + (z.1 + y.2) := by rw [h, k]
    _ = _ := by ring

abbrev CancelMiddleDifference := p092_l28

def differenceSetoid : Setoid (ℕ × ℕ) where
  r := SameDifference
  iseqv := ⟨fun x => (exercise_4_1_1 x x).1, fun {x y} => (exercise_4_1_1 x y).2,
    fun {x y z} => p092_l28 x y z⟩

abbrev definition_4_1_1 := Quotient differenceSetoid

abbrev Difference := definition_4_1_1

def definition_4_1_1_pair (a b : ℕ) : Difference := Quotient.mk differenceSetoid (a, b)

abbrev Diff := definition_4_1_1_pair

theorem definition_4_1_1_eq (a b c d : ℕ) : Diff a b = Diff c d ↔ a + d = c + b :=
  Quotient.eq

abbrev CrossAddCriterion := definition_4_1_1_eq

theorem p092_l37 (a b : ℕ) :
    {p : ℕ × ℕ | Diff a b = Diff p.1 p.2} = {p | SameDifference (a,b) p} := by
  ext p
  exact CrossAddCriterion a b p.1 p.2

abbrev DifferenceFiberIsClass := p092_l37

theorem p092_l20 : Diff 3 5 = Diff 2 4 ∧ Diff 3 5 ≠ Diff 2 3 :=
  ⟨(CrossAddCriterion 3 5 2 4).2 rfl, fun h => by
    have := (CrossAddCriterion 3 5 2 3).1 h
    omega⟩

abbrev EqualAndUnequalPairs := p092_l20

def definition_4_1_2_sum (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 + y.1, x.2 + y.2)

abbrev SumPair := definition_4_1_2_sum

def definition_4_1_2_product (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

abbrev ProductPair := definition_4_1_2_product

theorem lemma_4_1_3 (x x' y : ℕ × ℕ) (h : SameDifference x x') :
    SameDifference (SumPair x y) (SumPair x' y) ∧
    SameDifference (ProductPair x y) (ProductPair x' y) ∧
    SameDifference (SumPair y x) (SumPair y x') ∧
    SameDifference (ProductPair y x) (ProductPair y x') := by
  change x.1 + x'.2 = x'.1 + x.2 at h
  simp only [SameDifference, definition_4_1_1_rel, SumPair, definition_4_1_2_sum,
    ProductPair, definition_4_1_2_product]
  refine ⟨by omega, ?_, by omega, ?_⟩
  all_goals
    calc
      _ = y.1 * (x.1 + x'.2) + y.2 * (x'.1 + x.2) := by ring
      _ = y.1 * (x'.1 + x.2) + y.2 * (x.1 + x'.2) := by rw [h]
      _ = _ := by ring

abbrev DifferenceSubstitution := lemma_4_1_3

def definition_4_1_2_add (x y : Difference) : Difference :=
  Quotient.liftOn₂' x y (fun a b => Quotient.mk differenceSetoid (SumPair a b))
    fun a b c d h k => Quotient.sound
      (p092_l28 _ _ _ (lemma_4_1_3 a c b h).1 (lemma_4_1_3 b d c k).2.2.1)

abbrev AddDiff := definition_4_1_2_add

def definition_4_1_2_mul (x y : Difference) : Difference :=
  Quotient.liftOn₂' x y (fun a b => Quotient.mk differenceSetoid (ProductPair a b))
    fun a b c d h k => Quotient.sound
      (p092_l28 _ _ _ (lemma_4_1_3 a c b h).2.1 (lemma_4_1_3 b d c k).2.2.2)

abbrev MulDiff := definition_4_1_2_mul

local infixl:65 " +ᵈ " => AddDiff
local infixl:70 " *ᵈ " => MulDiff

theorem p091_l12 : Diff 3 5 = Diff 2 4 ∧ Diff 3 5 ≠ Diff 1 6 ∧
    Diff 3 5 +ᵈ Diff 6 2 = Diff 2 0 :=
  ⟨p092_l20.1, fun h => by have := (CrossAddCriterion 3 5 1 6).1 h; omega,
    (CrossAddCriterion 9 7 2 0).2 rfl⟩

abbrev OpeningDifferenceExamples := p091_l12

theorem p093_l18 : Diff 3 5 +ᵈ Diff 1 4 = Diff 4 9 ∧
    Diff 3 5 +ᵈ Diff 1 4 = Diff 2 4 +ᵈ Diff 1 4 :=
  ⟨rfl, congrArg (fun x => x +ᵈ Diff 1 4) p092_l20.1⟩

abbrev SubstituteInSampleSum := p093_l18

def p094_l06 (n : ℕ) := Diff n 0

abbrev FromNatural := p094_l06

theorem p094_l07 (m n : ℕ) :
    FromNatural m +ᵈ FromNatural n = FromNatural (m + n) ∧
    FromNatural m *ᵈ FromNatural n = FromNatural (m * n) ∧
    (FromNatural m = FromNatural n ↔ m = n) :=
  ⟨rfl, (CrossAddCriterion (m*n + 0*0) (m*0 + 0*n) (m*n) 0).2 (by simp),
    CrossAddCriterion m 0 n 0⟩

abbrev NaturalArithmeticEmbedding := p094_l07

theorem p094_l14 : FromNatural 0 = Diff 0 0 ∧ FromNatural 1 = Diff 1 0 ∧
    FromNatural 3 = Diff 3 0 ∧ FromNatural 3 = Diff 4 1 ∧ FromNatural 3 = Diff 5 2 :=
  ⟨rfl, rfl, rfl, (CrossAddCriterion 3 0 4 1).2 rfl, (CrossAddCriterion 3 0 5 2).2 rfl⟩

abbrev RepresentativesOfSmallNaturals := p094_l14

def p094_l19 (x : Difference) := x +ᵈ FromNatural 1

abbrev IncrementDiff := p094_l19

theorem p094_l20 (n : ℕ) : IncrementDiff (FromNatural n) = FromNatural n.succ := rfl

abbrev ExtendSuccessor := p094_l20

theorem exercise_4_1_2 (x y : ℕ × ℕ) (h : SameDifference x y) :
    SameDifference x.swap y.swap := by
  change x.1 + y.2 = y.1 + x.2 at h
  change x.2 + y.1 = y.2 + x.1
  omega

abbrev SwapPreservesDifference := exercise_4_1_2

def definition_4_1_4 (x : Difference) : Difference :=
  Quotient.liftOn' x (fun p => Quotient.mk differenceSetoid p.swap)
    fun a b h => Quotient.sound (exercise_4_1_2 a b h)

abbrev NegDiff := definition_4_1_4

theorem p094_l27 (n : ℕ) : NegDiff (FromNatural n) = Diff 0 n ∧
    NegDiff (Diff 3 5) = Diff 5 3 := ⟨rfl, rfl⟩

abbrev NegationBySwapping := p094_l27

def ExactlyOneOfThree (P Q R : Prop) : Prop :=
  (P ∨ Q ∨ R) ∧ ¬(P ∧ Q) ∧ ¬(P ∧ R) ∧ ¬(Q ∧ R)

def p095_l15 (x : Difference) := ∃ n : ℕ, 0 < n ∧ x = NegDiff (FromNatural n)

abbrev NegativeDifference := p095_l15

theorem lemma_4_1_5 (x : Difference) :
    ExactlyOneOfThree (x = FromNatural 0) (∃ n : ℕ, 0 < n ∧ x = FromNatural n)
      (NegativeDifference x) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨a,b⟩
  change ExactlyOneOfThree (Diff a b = Diff 0 0) (∃ n : ℕ, 0 < n ∧ Diff a b = Diff n 0)
    (∃ n : ℕ, 0 < n ∧ Diff a b = Diff 0 n)
  simp only [ExactlyOneOfThree, CrossAddCriterion]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy a b with h | h | h
    · exact .inr (.inr ⟨b-a, by omega, by omega⟩)
    · exact .inl (by omega)
    · exact .inr (.inl ⟨a-b, by omega, by omega⟩)
  · rintro ⟨_, n, _, _⟩; omega
  · rintro ⟨_, n, _, _⟩; omega
  · rintro ⟨⟨m, _, _⟩, n, _, _⟩; omega

abbrev DifferenceSignTrichotomy := lemma_4_1_5

theorem proposition_4_1_6_add_comm (x y : Difference) : x +ᵈ y = y +ᵈ x := by
  refine Quotient.inductionOn₂' x y ?_
  rintro ⟨a,b⟩ ⟨c,d⟩
  exact (CrossAddCriterion (a+c) (b+d) (c+a) (d+b)).2 (by ring)

abbrev DifferenceAddComm := proposition_4_1_6_add_comm

theorem proposition_4_1_6_add_assoc (x y z : Difference) :
    x +ᵈ y +ᵈ z = x +ᵈ (y +ᵈ z) := by
  refine Quotient.inductionOn₃' x y z ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  exact (CrossAddCriterion (a+c+e) (b+d+f) (a+(c+e)) (b+(d+f))).2 (by ring)

abbrev DifferenceAddAssoc := proposition_4_1_6_add_assoc

theorem proposition_4_1_6_zero (x : Difference) :
    x +ᵈ FromNatural 0 = x ∧ FromNatural 0 +ᵈ x = x := by
  have h : x +ᵈ FromNatural 0 = x := by
    refine Quotient.inductionOn' x ?_
    rintro ⟨a,b⟩
    rfl
  exact ⟨h, (DifferenceAddComm _ _).trans h⟩

abbrev DifferenceAddIdentity := proposition_4_1_6_zero

theorem proposition_4_1_6_neg (x : Difference) :
    x +ᵈ NegDiff x = FromNatural 0 ∧ NegDiff x +ᵈ x = FromNatural 0 := by
  have h : x +ᵈ NegDiff x = FromNatural 0 := by
    refine Quotient.inductionOn' x ?_
    rintro ⟨a,b⟩
    exact (CrossAddCriterion (a+b) (b+a) 0 0).2 (by ring)
  exact ⟨h, (DifferenceAddComm _ _).trans h⟩

abbrev DifferenceAddInverse := proposition_4_1_6_neg

theorem proposition_4_1_6_mul_comm (x y : Difference) : x *ᵈ y = y *ᵈ x := by
  refine Quotient.inductionOn₂' x y ?_
  rintro ⟨a,b⟩ ⟨c,d⟩
  exact (CrossAddCriterion (a*c+b*d) (a*d+b*c) (c*a+d*b) (c*b+d*a)).2 (by ring)

abbrev DifferenceMulComm := proposition_4_1_6_mul_comm

theorem p096_l20 (a b c d e f : ℕ) :
    ProductPair (ProductPair (a,b) (c,d)) (e,f) =
      (a*c*e+b*d*e+a*d*f+b*c*f, a*c*f+b*d*f+a*d*e+b*c*e) ∧
    ProductPair (a,b) (ProductPair (c,d) (e,f)) =
      (a*c*e+b*d*e+a*d*f+b*c*f, a*c*f+b*d*f+a*d*e+b*c*e) := by
  constructor <;> apply Prod.ext <;>
    simp only [ProductPair, definition_4_1_2_product] <;> ring

abbrev TripleDifferenceExpansion := p096_l20

theorem proposition_4_1_6_mul_assoc (x y z : Difference) :
    x *ᵈ y *ᵈ z = x *ᵈ (y *ᵈ z) := by
  refine Quotient.inductionOn₃' x y z ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  obtain ⟨l,r⟩ := TripleDifferenceExpansion a b c d e f
  exact congrArg (Quotient.mk differenceSetoid) (l.trans r.symm)

abbrev DifferenceMulAssoc := proposition_4_1_6_mul_assoc

theorem proposition_4_1_6_one (x : Difference) :
    x *ᵈ FromNatural 1 = x ∧ FromNatural 1 *ᵈ x = x := by
  have h : x *ᵈ FromNatural 1 = x := by
    refine Quotient.inductionOn' x ?_
    rintro ⟨a,b⟩
    exact (CrossAddCriterion (a*1+b*0) (a*0+b*1) a b).2 (by ring)
  exact ⟨h, (DifferenceMulComm _ _).trans h⟩

abbrev DifferenceMulIdentity := proposition_4_1_6_one

theorem proposition_4_1_6_left (x y z : Difference) :
    x *ᵈ (y +ᵈ z) = x *ᵈ y +ᵈ x *ᵈ z := by
  refine Quotient.inductionOn₃' x y z ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  exact (CrossAddCriterion (a*(c+e)+b*(d+f)) (a*(d+f)+b*(c+e))
    (a*c+b*d+(a*e+b*f)) (a*d+b*c+(a*f+b*e))).2 (by ring)

abbrev DifferenceLeftDistrib := proposition_4_1_6_left

theorem proposition_4_1_6_right (x y z : Difference) :
    (y +ᵈ z) *ᵈ x = y *ᵈ x +ᵈ z *ᵈ x := by
  rw [DifferenceMulComm _ x, DifferenceLeftDistrib, DifferenceMulComm x y, DifferenceMulComm x z]

abbrev DifferenceRightDistrib := proposition_4_1_6_right

theorem exercise_4_1_4 (x y z : Difference) :
    x +ᵈ y = y +ᵈ x ∧ x +ᵈ y +ᵈ z = x +ᵈ (y +ᵈ z) ∧
    (x +ᵈ FromNatural 0 = x ∧ FromNatural 0 +ᵈ x = x) ∧
    (x +ᵈ NegDiff x = FromNatural 0 ∧ NegDiff x +ᵈ x = FromNatural 0) ∧
    x *ᵈ y = y *ᵈ x ∧ (x *ᵈ FromNatural 1 = x ∧ FromNatural 1 *ᵈ x = x) ∧
    x *ᵈ (y +ᵈ z) = x *ᵈ y +ᵈ x *ᵈ z ∧ (y +ᵈ z) *ᵈ x = y *ᵈ x +ᵈ z *ᵈ x :=
  ⟨DifferenceAddComm x y, DifferenceAddAssoc x y z, DifferenceAddIdentity x,
    DifferenceAddInverse x, DifferenceMulComm x y, DifferenceMulIdentity x,
    DifferenceLeftDistrib x y z, DifferenceRightDistrib x y z⟩

abbrev RemainingDifferenceLaws := exercise_4_1_4

theorem exercise_4_1_3 (x : Difference) : NegDiff (FromNatural 1) *ᵈ x = NegDiff x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨a,b⟩
  exact (CrossAddCriterion (0*a+1*b) (0*b+1*a) b a).2 (by ring)

abbrev MultiplyDifferenceByMinusOne := exercise_4_1_3

def p096_l29 (x y : Difference) := x +ᵈ NegDiff y

abbrev SubDiff := p096_l29

theorem p096_l32 {x x' y y' : Difference} (hx : x = x') (hy : y = y') :
    SubDiff x y = SubDiff x' y' := congrArg₂ SubDiff hx hy

abbrev SubstitutionInSubtraction := @p096_l32

theorem p096_l36 (a b : ℕ) : SubDiff (FromNatural a) (FromNatural b) = Diff a b :=
  (CrossAddCriterion (a+0) (0+b) a b).2 (by simp)

abbrev FormalDifferenceIsSubtraction := p096_l36

def differenceValue (x : Difference) : ℤ :=
  Quotient.liftOn' x (fun p => (p.1 : ℤ) - p.2) fun p q h => by
    change p.1 + q.2 = q.1 + p.2 at h
    omega

theorem p091_l11 : Function.Bijective differenceValue := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂' x y ?_
    rintro ⟨a,b⟩ ⟨c,d⟩
    change (a : ℤ) - b = (c : ℤ) - d → Diff a b = Diff c d
    rw [CrossAddCriterion]
    omega
  · intro z
    refine ⟨Diff z.toNat (-z).toNat, ?_⟩
    change (z.toNat : ℤ) - (-z).toNat = z
    omega

abbrev DifferencesPresentIntegers := p091_l11

theorem p094_l12 (n : ℕ) : differenceValue (FromNatural n) = n := by
  change (n : ℤ) - ↑(0 : ℕ) = n
  simp

abbrev EvaluateNaturalDifference := p094_l12

theorem p091_l21 (a b c d : ℕ) :
    ((a : ℤ) - b = (c : ℤ) - d ↔ a + d = c + b) ∧
    (a : ℤ) - b + (c - (d : ℤ)) = ↑(a+c) - (↑(b+d) : ℤ) ∧
    ((a : ℤ) - b) * (c - (d : ℤ)) = ↑(a*c+b*d) - (↑(a*d+b*c) : ℤ) := by
  refine ⟨by omega, by omega, ?_⟩
  push_cast
  ring

abbrev OrdinaryDifferenceCalculations := p091_l21

theorem p092_l06 (x y : Difference) :
    differenceValue (x +ᵈ y) = differenceValue x + differenceValue y ∧
    differenceValue (x *ᵈ y) = differenceValue x * differenceValue y ∧
    differenceValue (NegDiff x) = -differenceValue x ∧
    differenceValue (SubDiff x y) = differenceValue x - differenceValue y := by
  refine Quotient.inductionOn₂' x y ?_
  rintro ⟨a,b⟩ ⟨c,d⟩
  refine ⟨(p091_l21 a b c d).2.1.symm, (p091_l21 a b c d).2.2.symm, ?_, ?_⟩
  · change (b : ℤ) - a = -((a : ℤ) - b)
    omega
  · change (↑(a+d) : ℤ) - ↑(b+c) = ((a : ℤ) - b) - ((c : ℤ) - d)
    omega

abbrev DifferenceOperationBridge := p092_l06

abbrev remark_4_1_7 : CommRing ℤ := inferInstance

abbrev IntegerCommRing := remark_4_1_7

abbrev remark_4_1_7_ring : Ring ℤ := inferInstance

abbrev ForgetIntegerCommutativity := remark_4_1_7_ring

end Tao.Analysis1.Chapter04
