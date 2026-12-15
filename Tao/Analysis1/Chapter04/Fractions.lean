import Tao.Analysis1.Chapter04.IntegerOrder
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.LinearCombination

/-! §4.2. Denominators have either sign. Cross multiplication is used
before introducing division, including in the proof of the field laws. -/

noncomputable section
namespace Tao.Analysis1.Chapter04

abbrev definition_4_2_1_pair := ℤ × {b : ℤ // b ≠ 0}

abbrev FractionPair := definition_4_2_1_pair

def definition_4_2_1_rel (x y : FractionPair) := x.1 * y.2.val = y.1 * x.2.val

abbrev SameRatio := definition_4_2_1_rel

theorem exercise_4_2_1 : Equivalence SameRatio := by
  refine ⟨fun x => rfl, fun {x y} h => Eq.symm h, ?_⟩
  intro x y z h k
  unfold SameRatio definition_4_2_1_rel at *
  refine IntegerCancellation _ _ y.2.val ?_ y.2.property
  calc
    _ = (x.1 * y.2.val) * z.2.val := by ring
    _ = (y.1 * z.2.val) * x.2.val := by rw [h]; ring
    _ = _ := by rw [k]; ring

abbrev FractionEquivalence := exercise_4_2_1

def fractionSetoid : Setoid FractionPair := ⟨SameRatio, FractionEquivalence⟩

abbrev definition_4_2_1 := Quotient fractionSetoid

abbrev Fraction := definition_4_2_1

def fractionClass (p : FractionPair) := Quotient.mk fractionSetoid p

def definition_4_2_1_mk (a b : ℤ) (hb : b ≠ 0) : Fraction :=
  fractionClass (a, ⟨b,hb⟩)

abbrev Frac := definition_4_2_1_mk

theorem definition_4_2_1_eq (p q : FractionPair) :
    fractionClass p = fractionClass q ↔ p.1*q.2.val = q.1*p.2.val := Quotient.eq

abbrev FractionCriterion := definition_4_2_1_eq

theorem p092_l43 (p : FractionPair) :
    {q | fractionClass p = fractionClass q} = {q | SameRatio p q} := by
  ext q
  exact FractionCriterion p q

abbrev FractionFiberIsClass := p092_l43

theorem p099_l15 : Frac 3 4 (by decide) = Frac 6 8 (by decide) ∧
    Frac 6 8 (by decide) = Frac (-3) (-4) (by decide) ∧
    Frac 3 4 (by decide) ≠ Frac 4 3 (by decide) := by
  unfold Frac definition_4_2_1_mk
  norm_num [FractionCriterion]

abbrev ThreeQuartersRepresentatives := p099_l15

theorem p099_l28 (x y : FractionPair) : x.2.val * y.2.val ≠ 0 :=
  fun h => y.2.property ((IntegerZeroProduct _ _ h).resolve_left x.2.property)

abbrev NonzeroProductDenominator := p099_l28

def definition_4_2_2_sum (x y : FractionPair) : FractionPair :=
  (x.1 * y.2.val + x.2.val * y.1, ⟨x.2.val * y.2.val, NonzeroProductDenominator x y⟩)

abbrev FractionSumPair := definition_4_2_2_sum

def definition_4_2_2_product (x y : FractionPair) : FractionPair :=
  (x.1 * y.1, ⟨x.2.val * y.2.val, NonzeroProductDenominator x y⟩)

abbrev FractionProductPair := definition_4_2_2_product

def definition_4_2_2_negative (x : FractionPair) : FractionPair := (-x.1, x.2)

abbrev FractionNegPair := definition_4_2_2_negative

theorem lemma_4_2_3_add (x x' y : FractionPair) (h : SameRatio x x') :
    SameRatio (FractionSumPair x y) (FractionSumPair x' y) ∧
    SameRatio (FractionSumPair y x) (FractionSumPair y x') := by
  unfold SameRatio definition_4_2_1_rel at h
  simp only [SameRatio, definition_4_2_1_rel, FractionSumPair, definition_4_2_2_sum]
  constructor <;> linear_combination y.2.val ^ 2 * h

abbrev FractionSumSubstitution := lemma_4_2_3_add

theorem exercise_4_2_2 (x x' y : FractionPair) (h : SameRatio x x') :
    SameRatio (FractionProductPair x y) (FractionProductPair x' y) ∧
    SameRatio (FractionProductPair y x) (FractionProductPair y x') ∧
    SameRatio (FractionNegPair x) (FractionNegPair x') := by
  unfold SameRatio definition_4_2_1_rel at h
  simp only [SameRatio, definition_4_2_1_rel, FractionProductPair, definition_4_2_2_product,
    FractionNegPair, definition_4_2_2_negative]
  refine ⟨?_, ?_, by rw [neg_mul, neg_mul, h]⟩
  all_goals linear_combination y.1 * y.2.val * h

abbrev ProductAndNegationSubstitution := exercise_4_2_2

theorem lemma_4_2_3 (x y x' y' : FractionPair) (h : SameRatio x x') (k : SameRatio y y') :
    SameRatio (FractionSumPair x y) (FractionSumPair x' y') ∧
    SameRatio (FractionProductPair x y) (FractionProductPair x' y') ∧
    SameRatio (FractionNegPair x) (FractionNegPair x') :=
  ⟨FractionEquivalence.trans (lemma_4_2_3_add x x' y h).1 (lemma_4_2_3_add y y' x' k).2,
    FractionEquivalence.trans (exercise_4_2_2 x x' y h).1 (exercise_4_2_2 y y' x' k).2.1,
    (exercise_4_2_2 x x' y h).2.2⟩

abbrev FractionSubstitution := lemma_4_2_3

def definition_4_2_2_add (x y : Fraction) : Fraction :=
  Quotient.liftOn₂' x y (fun p q => fractionClass (FractionSumPair p q))
    fun p q r s h k => Quotient.sound (FractionSubstitution p q r s h k).1

abbrev AddFrac := definition_4_2_2_add

def definition_4_2_2_mul (x y : Fraction) : Fraction :=
  Quotient.liftOn₂' x y (fun p q => fractionClass (FractionProductPair p q))
    fun p q r s h k => Quotient.sound (FractionSubstitution p q r s h k).2.1

abbrev MulFrac := definition_4_2_2_mul

def definition_4_2_2_neg (x : Fraction) : Fraction :=
  Quotient.liftOn' x (fun p => fractionClass (FractionNegPair p))
    fun p q h => Quotient.sound (exercise_4_2_2 p q p h).2.2

abbrev NegFrac := definition_4_2_2_neg

local infixl:65 " +ᶠ " => AddFrac
local infixl:70 " *ᶠ " => MulFrac

def p100_l14 (n : ℤ) : Fraction := Frac n 1 one_ne_zero

abbrev FromInteger := p100_l14

theorem p100_l16 (a b : ℤ) :
    FromInteger a +ᶠ FromInteger b = FromInteger (a+b) ∧
    FromInteger a *ᶠ FromInteger b = FromInteger (a*b) ∧
    NegFrac (FromInteger a) = FromInteger (-a) ∧
    (FromInteger a = FromInteger b ↔ a = b) := by
  unfold FromInteger p100_l14 Frac definition_4_2_1_mk
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply Quotient.sound
    change (a*1+1*b)*1 = (a+b)*(1*1)
    ring
  · apply Quotient.sound
    change a*b*1 = a*b*(1*1)
    ring
  · simp [FractionCriterion]

abbrev IntegerArithmeticEmbedding := p100_l16

theorem p100_l26 (p : FractionPair) : fractionClass p = FromInteger 0 ↔ p.1 = 0 := by
  simp [FromInteger, p100_l14, Frac, definition_4_2_1_mk, FractionCriterion]

abbrev ZeroNumeratorCriterion := p100_l26

def flipFraction (p : FractionPair) (hp : p.1 ≠ 0) : FractionPair := (p.2.val, ⟨p.1,hp⟩)

theorem p100_l31 (p q : FractionPair) (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (h : SameRatio p q) :
    SameRatio (flipFraction p hp) (flipFraction q hq) := by
  change p.2.val * q.1 = q.2.val * p.1
  rw [mul_comm p.2.val, mul_comm q.2.val]
  exact Eq.symm h

abbrev ReciprocalSubstitution := p100_l31

def p100_l29 (x : Fraction) (hx : x ≠ FromInteger 0) : Fraction :=
  fractionClass (flipFraction x.out (fun e => hx
    ((Quotient.out_eq' x).symm.trans ((ZeroNumeratorCriterion x.out).2 e))))

abbrev InvFrac := p100_l29

theorem p100_l30 (p : FractionPair) (h : fractionClass p ≠ FromInteger 0) :
    InvFrac (fractionClass p) h =
      fractionClass (flipFraction p (mt (ZeroNumeratorCriterion p).mpr h)) := by
  unfold InvFrac p100_l29
  apply Quotient.sound
  exact ReciprocalSubstitution _ _ _ _ (Quotient.exact (Quotient.out_eq' (fractionClass p)))

abbrev ReciprocalOnRepresentatives := p100_l30

theorem p100_l34 : ¬ ∃ f : Fraction → ℤ, ∀ a b (hb : b ≠ 0), f (Frac a b hb) = a := by
  rintro ⟨f, hf⟩
  have e := congrArg f p099_l15.1
  rw [hf, hf] at e
  omega

abbrev NumeratorDoesNotDescend := p100_l34

private theorem addRep (p q : FractionPair) :
    fractionClass p +ᶠ fractionClass q = fractionClass (FractionSumPair p q) := rfl

private theorem mulRep (p q : FractionPair) :
    fractionClass p *ᶠ fractionClass q = fractionClass (FractionProductPair p q) := rfl

private theorem negRep (p : FractionPair) :
    NegFrac (fractionClass p) = fractionClass (FractionNegPair p) := rfl

private theorem hasRep (x : Fraction) : ∃ p, x = fractionClass p :=
  ⟨x.out, (Quotient.out_eq' x).symm⟩

theorem p101_l26 (p q r : FractionPair) :
    FractionSumPair (FractionSumPair p q) r = FractionSumPair p (FractionSumPair q r) ∧
    (FractionSumPair (FractionSumPair p q) r).1 =
      p.1*q.2.val*r.2.val + p.2.val*q.1*r.2.val + p.2.val*q.2.val*r.1 := by
  refine ⟨Prod.ext ?_ (Subtype.ext ?_), ?_⟩
  all_goals simp only [FractionSumPair, definition_4_2_2_sum] <;> ring

abbrev TripleFractionSumExpansion := p101_l26

theorem proposition_4_2_4_add_assoc (x y z : Fraction) :
    x +ᶠ y +ᶠ z = x +ᶠ (y +ᶠ z) := by
  obtain ⟨p,rfl⟩ := hasRep x
  obtain ⟨q,rfl⟩ := hasRep y
  obtain ⟨r,rfl⟩ := hasRep z
  exact congrArg fractionClass (TripleFractionSumExpansion p q r).1

abbrev FractionAddAssoc := proposition_4_2_4_add_assoc

theorem proposition_4_2_4_add_comm (x y : Fraction) : x +ᶠ y = y +ᶠ x := by
  obtain ⟨p,rfl⟩ := hasRep x
  obtain ⟨q,rfl⟩ := hasRep y
  simp only [addRep, FractionCriterion, FractionSumPair, definition_4_2_2_sum]
  ring

abbrev FractionAddComm := proposition_4_2_4_add_comm

theorem proposition_4_2_4_zero (x : Fraction) :
    x +ᶠ FromInteger 0 = x ∧ FromInteger 0 +ᶠ x = x := by
  have e : x +ᶠ FromInteger 0 = x := by
    obtain ⟨p,rfl⟩ := hasRep x
    simp [FromInteger, p100_l14, Frac, definition_4_2_1_mk, addRep, FractionCriterion,
      FractionSumPair, definition_4_2_2_sum]
  exact ⟨e, (FractionAddComm _ _).trans e⟩

abbrev FractionZero := proposition_4_2_4_zero

theorem proposition_4_2_4_neg (x : Fraction) :
    x +ᶠ NegFrac x = FromInteger 0 ∧ NegFrac x +ᶠ x = FromInteger 0 := by
  have e : x +ᶠ NegFrac x = FromInteger 0 := by
    obtain ⟨p,rfl⟩ := hasRep x
    rw [negRep, addRep, ZeroNumeratorCriterion]
    change p.1 * p.2.val + p.2.val * -p.1 = 0
    ring
  exact ⟨e, (FractionAddComm _ _).trans e⟩

abbrev FractionOpposite := proposition_4_2_4_neg

theorem proposition_4_2_4_mul_comm (x y : Fraction) : x *ᶠ y = y *ᶠ x := by
  obtain ⟨p,rfl⟩ := hasRep x
  obtain ⟨q,rfl⟩ := hasRep y
  simp only [mulRep, FractionCriterion, FractionProductPair, definition_4_2_2_product]
  ring

abbrev FractionMulComm := proposition_4_2_4_mul_comm

theorem proposition_4_2_4_mul_assoc (x y z : Fraction) :
    x *ᶠ y *ᶠ z = x *ᶠ (y *ᶠ z) := by
  obtain ⟨p,rfl⟩ := hasRep x
  obtain ⟨q,rfl⟩ := hasRep y
  obtain ⟨r,rfl⟩ := hasRep z
  simp only [mulRep, FractionCriterion, FractionProductPair, definition_4_2_2_product]
  ring

abbrev FractionMulAssoc := proposition_4_2_4_mul_assoc

theorem proposition_4_2_4_one (x : Fraction) :
    x *ᶠ FromInteger 1 = x ∧ FromInteger 1 *ᶠ x = x := by
  have e : x *ᶠ FromInteger 1 = x := by
    obtain ⟨p,rfl⟩ := hasRep x
    simp [FromInteger, p100_l14, Frac, definition_4_2_1_mk, mulRep, FractionCriterion,
      FractionProductPair, definition_4_2_2_product]
  exact ⟨e, (FractionMulComm _ _).trans e⟩

abbrev FractionOne := proposition_4_2_4_one

theorem proposition_4_2_4_left (x y z : Fraction) :
    x *ᶠ (y +ᶠ z) = x *ᶠ y +ᶠ x *ᶠ z := by
  obtain ⟨p,rfl⟩ := hasRep x
  obtain ⟨q,rfl⟩ := hasRep y
  obtain ⟨r,rfl⟩ := hasRep z
  simp only [addRep, mulRep, FractionCriterion, FractionProductPair, definition_4_2_2_product,
    FractionSumPair, definition_4_2_2_sum]
  ring

abbrev FractionLeftDistrib := proposition_4_2_4_left

theorem proposition_4_2_4_right (x y z : Fraction) :
    (y +ᶠ z) *ᶠ x = y *ᶠ x +ᶠ z *ᶠ x := by
  rw [FractionMulComm _ x, FractionLeftDistrib, FractionMulComm x y, FractionMulComm x z]

abbrev FractionRightDistrib := proposition_4_2_4_right

theorem proposition_4_2_4_inv (x : Fraction) (h : x ≠ FromInteger 0) :
    x *ᶠ InvFrac x h = FromInteger 1 ∧ InvFrac x h *ᶠ x = FromInteger 1 := by
  have e : x *ᶠ InvFrac x h = FromInteger 1 := by
    obtain ⟨p,rfl⟩ := hasRep x
    rw [ReciprocalOnRepresentatives, mulRep]
    unfold FromInteger p100_l14 Frac definition_4_2_1_mk
    rw [FractionCriterion]
    change p.1 * p.2.val * 1 = 1 * (p.2.val * p.1)
    ring
  exact ⟨e, (FractionMulComm _ _).trans e⟩

abbrev FractionInverse := proposition_4_2_4_inv

theorem exercise_4_2_3 (x y z : Fraction) :
    x +ᶠ y = y +ᶠ x ∧ (x +ᶠ FromInteger 0 = x ∧ FromInteger 0 +ᶠ x = x) ∧
    (x +ᶠ NegFrac x = FromInteger 0 ∧ NegFrac x +ᶠ x = FromInteger 0) ∧
    x *ᶠ y = y *ᶠ x ∧ x *ᶠ y *ᶠ z = x *ᶠ (y *ᶠ z) ∧
    (x *ᶠ FromInteger 1 = x ∧ FromInteger 1 *ᶠ x = x) ∧
    x *ᶠ (y +ᶠ z) = x *ᶠ y +ᶠ x *ᶠ z ∧ (y +ᶠ z) *ᶠ x = y *ᶠ x +ᶠ z *ᶠ x ∧
    ∀ h : x ≠ FromInteger 0, x *ᶠ InvFrac x h = FromInteger 1 ∧ InvFrac x h *ᶠ x = FromInteger 1 :=
  ⟨FractionAddComm x y, FractionZero x, FractionOpposite x, FractionMulComm x y,
    FractionMulAssoc x y z, FractionOne x, FractionLeftDistrib x y z,
    FractionRightDistrib x y z, FractionInverse x⟩

abbrev RemainingFractionLaws := exercise_4_2_3

def p102_l04 (x y : Fraction) (h : y ≠ FromInteger 0) := x *ᶠ InvFrac y h

abbrev DivFrac := p102_l04

theorem p102_l07 :
    ∃ h : Frac 5 6 (by decide) ≠ FromInteger 0,
      DivFrac (Frac 3 4 (by decide)) (Frac 5 6 (by decide)) h =
        Frac 3 4 (by decide) *ᶠ Frac 6 5 (by decide) ∧
      Frac 3 4 (by decide) *ᶠ Frac 6 5 (by decide) = Frac 18 20 (by decide) ∧
      Frac 18 20 (by decide) = Frac 9 10 (by decide) := by
  unfold Frac definition_4_2_1_mk
  refine ⟨by rw [Ne, ZeroNumeratorCriterion]; decide, ?_, rfl, ?_⟩
  · unfold DivFrac p102_l04
    rw [ReciprocalOnRepresentatives] <;> rfl
  · rw [FractionCriterion]
    decide

abbrev ThreeQuartersOverFiveSixths := p102_l07

theorem p102_l09 (a b : ℤ) (hb : b ≠ 0) :
    ∃ h : FromInteger b ≠ FromInteger 0, DivFrac (FromInteger a) (FromInteger b) h = Frac a b hb := by
  refine ⟨mt (IntegerArithmeticEmbedding b 0).2.2.2.mp hb, ?_⟩
  unfold DivFrac p102_l04 FromInteger p100_l14 Frac definition_4_2_1_mk
  rw [ReciprocalOnRepresentatives, mulRep, FractionCriterion]
  change a * 1 * b = a * (1*b)
  ring

abbrev FormalFractionIsDivision := p102_l09

def p102_l12 (x y : Fraction) := x +ᶠ NegFrac y

abbrev SubFrac := p102_l12

private theorem castDen (p : FractionPair) : (p.2.val : ℚ) ≠ 0 := by exact_mod_cast p.2.property

private theorem ratio_eq (p q : FractionPair) :
    (p.1 : ℚ) / p.2.val = (q.1 : ℚ) / q.2.val ↔ SameRatio p q := by
  rw [div_eq_div_iff (castDen p) (castDen q)]
  unfold SameRatio definition_4_2_1_rel
  norm_cast

def fractionValue (x : Fraction) : ℚ :=
  Quotient.liftOn' x (fun p => (p.1 : ℚ) / p.2.val) fun p q h => (ratio_eq p q).mpr h

theorem p098_l39 : Function.Bijective fractionValue := by
  constructor
  · intro x y
    obtain ⟨p,rfl⟩ := hasRep x
    obtain ⟨q,rfl⟩ := hasRep y
    exact fun e => Quotient.sound ((ratio_eq p q).mp e)
  · intro x
    refine ⟨Frac x.num x.den (by exact_mod_cast x.den_ne_zero), ?_⟩
    change (x.num : ℚ) / (↑(x.den : ℤ) : ℚ) = x
    simpa using Rat.num_div_den x

abbrev FractionsPresentRationals := p098_l39

theorem p099_l06 (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : ℚ) / b = (c : ℚ) / d ↔ a*d = c*b :=
  ratio_eq (a, ⟨b, hb⟩) (c, ⟨d, hd⟩)

abbrev OrdinaryFractionCriterion := p099_l06

theorem p100_l24 (a : ℤ) (n : ℕ) :
    fractionValue (FromInteger a) = a ∧ fractionValue (FromInteger n) = n ∧
    fractionValue (FromInteger 0) = 0 ∧ fractionValue (FromInteger 1) = 1 := by
  have e (b : ℤ) : fractionValue (FromInteger b) = b := by
    change (b : ℚ) / (↑(1 : ℤ) : ℚ) = b
    simp
  simp [e]

abbrev FractionNumeralValues := p100_l24

theorem p099_l18 (x y : Fraction) :
    fractionValue (x +ᶠ y) = fractionValue x + fractionValue y ∧
    fractionValue (x *ᶠ y) = fractionValue x * fractionValue y ∧
    fractionValue (NegFrac x) = -fractionValue x := by
  obtain ⟨p,rfl⟩ := hasRep x
  obtain ⟨q,rfl⟩ := hasRep y
  refine ⟨?_, ?_, ?_⟩
  · change (↑(p.1*q.2.val+p.2.val*q.1) : ℚ) / ↑(p.2.val*q.2.val) =
      (p.1 : ℚ) / p.2.val + (q.1 : ℚ) / q.2.val
    push_cast
    exact (div_add_div _ _ (castDen p) (castDen q)).symm
  · change (↑(p.1*q.1) : ℚ) / ↑(p.2.val*q.2.val) =
      (p.1 : ℚ) / p.2.val * ((q.1 : ℚ) / q.2.val)
    push_cast
    exact (div_mul_div_comm _ _ _ _).symm
  · change (↑(-p.1) : ℚ) / p.2.val = -((p.1 : ℚ) / p.2.val)
    simp [neg_div]

abbrev FractionOperationBridge := p099_l18

theorem p102_l06 (x y : Fraction) (h : y ≠ FromInteger 0) :
    fractionValue (InvFrac y h) = (fractionValue y)⁻¹ ∧
    fractionValue (DivFrac x y h) = fractionValue x / fractionValue y ∧
    fractionValue (SubFrac x y) = fractionValue x - fractionValue y := by
  have e : fractionValue (InvFrac y h) = (fractionValue y)⁻¹ := by
    obtain ⟨p,rfl⟩ := hasRep y
    rw [ReciprocalOnRepresentatives]
    change (p.2.val : ℚ) / p.1 = ((p.1 : ℚ) / p.2.val)⁻¹
    rw [inv_div]
  refine ⟨e, ?_, ?_⟩
  · unfold DivFrac p102_l04
    rw [(FractionOperationBridge _ _).2.1, e, div_eq_mul_inv]
  · unfold SubFrac p102_l12
    rw [(FractionOperationBridge _ _).1, (FractionOperationBridge y y).2.2, sub_eq_add_neg]

abbrev DerivedFractionOperationBridge := p102_l06

theorem p099_l35 : ¬ ∃ D : ℚ → ℚ → ℚ, (∀ a b, D a b * b = a) ∧ (∀ c : ℚ, c * 0 = 0) := by
  rintro ⟨D, h, k⟩
  exact zero_ne_one ((k (D 1 0)).symm.trans (h 1 0))

abbrev NoUnrestrictedDivision := p099_l35

abbrev remark_4_2_5 : Field ℚ := inferInstance

abbrev RationalField := remark_4_2_5

end Tao.Analysis1.Chapter04
