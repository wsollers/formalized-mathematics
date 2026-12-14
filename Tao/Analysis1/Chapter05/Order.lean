import Tao.Analysis1.Chapter05.Reciprocals

/-! §5.4. Global sign bounds for some representative versus eventual bounds for every one. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Chapter04

-- 128:17-30 Strict positivity or negativity of all terms does not force that sign on the class.
theorem p128_l17 :
    (∀ i, 0 < shrinking i ∧ (-shrinking) i < 0) ∧
    FormalLimit shrinking = 0 ∧ FormalLimit (-shrinking) = 0 := by
  refine ⟨fun i => ⟨meshPos i,neg_lt_zero.mpr (meshPos i)⟩,ShrinkingClass.2,?_⟩
  rw [← NegateClass,ShrinkingClass.2,neg_zero]

abbrev PointwiseSignsFail := p128_l17

-- 128:30-33 Alternating the signs of the same magnitudes also gives zero.
theorem p128_l30 :
    ∃ a : Rep, (∀ i, a i = signs i * mesh i) ∧ 0 < a 0 ∧ a 1 < 0 ∧ FormalLimit a = 0 := by
  let f : StreamQ := fun i => signs i * mesh i
  have E : Equivalent f (0 : Rep) := by
    intro e he
    obtain ⟨N,H⟩ := (ShrinkingClass.1 e he).2
    refine ⟨he,N,fun n hn => ?_⟩
    simpa [f,abs_mul,signs,abs_pow] using H n hn
  let a := pack f ((TransferCauchy _ _ E).mpr (unpack _))
  refine ⟨a,fun _ => rfl,?_,?_,((SameClass a 0).mpr E).trans Real.mk_zero⟩
  · change 0 < f 0
    norm_num [f,signs,mesh]
  · change f 1 < 0
    norm_num [f,signs,mesh]

abbrev AlternatingMeshZero := p128_l30

-- 128:36-40 Uniform positive lower bound.
def definition_5_4_1_positive (a : StreamQ) := ∃ c : ℚ, 0 < c ∧ ∀ i, c ≤ a i

abbrev PositiveGap := definition_5_4_1_positive

-- 128:40-42 Uniform negative upper bound.
def definition_5_4_1_negative (a : StreamQ) := ∃ c : ℚ, 0 < c ∧ ∀ i, a i ≤ -c

abbrev NegativeGap := definition_5_4_1_negative

-- 128:39-42 Each gap forces all terms to have the indicated strict sign.
theorem definition_5_4_1_signs (a : StreamQ) :
    (PositiveGap a → ∀ i, 0 < a i) ∧ (NegativeGap a → ∀ i, a i < 0) := by
  constructor <;> rintro ⟨c,p,h⟩ i <;> linarith [h i]

abbrev GapForcesSign := definition_5_4_1_signs

-- 128:43-46 The upper approximants to one and their negatives are separated with gap one.
theorem example_5_4_2_decimal : PositiveGap overOne ∧ NegativeGap (-overOne) := by
  have h (i) : 1 ≤ overOne i := le_add_of_nonneg_right (meshPos i).le
  exact ⟨⟨1,zero_lt_one,h⟩,1,zero_lt_one,fun i => neg_le_neg (h i)⟩

abbrev DecimalSignGaps := example_5_4_2_decimal

-- 128:46-129:5 Separation alone need not determine a sign.
theorem example_5_4_2_signs : Away signs ∧ ¬ PositiveGap signs ∧ ¬ NegativeGap signs := by
  refine ⟨SignsSeparated,fun h => ?_,fun h => ?_⟩
  · have := (GapForcesSign signs).1 h 1
    norm_num [signs] at this
  · have := (GapForcesSign signs).2 h 0
    norm_num [signs] at this

abbrev UnsignedGap := example_5_4_2_signs

-- 129:6-9 Either signed gap suffices for separation, and they are incompatible.
theorem p129_l06 (a : StreamQ) :
    (PositiveGap a ∨ NegativeGap a → Away a) ∧ ¬ (PositiveGap a ∧ NegativeGap a) := by
  constructor
  · rintro (⟨c,p,h⟩|⟨c,p,h⟩)
    · exact ⟨c,p,fun i => (h i).trans (le_abs_self _)⟩
    · exact ⟨c,p,fun i => by linarith [h i,neg_le_abs (a i)]⟩
  · exact fun h => ((GapForcesSign a).1 h.1 0).not_gt ((GapForcesSign a).2 h.2 0)

abbrev SignedGapConsequences := p129_l06

-- 129:10-13 Positivity asks for a representative with a positive gap.
def definition_5_4_3_positive (x : ℝ) := ∃ a : Rep, FormalLimit a = x ∧ PositiveGap a

abbrev PositiveReal := definition_5_4_3_positive

-- 129:14-17 Negativity asks for a representative with a negative gap.
def definition_5_4_3_negative (x : ℝ) := ∃ a : Rep, FormalLimit a = x ∧ NegativeGap a

abbrev NegativeReal := definition_5_4_3_negative

-- 129:10-13 The positive-gap definition agrees with positive order on the completion.
theorem definition_5_4_3_pos_iff (x : ℝ) : PositiveReal x ↔ 0 < x := by
  constructor
  · rintro ⟨a,rfl,c,p,h⟩
    exact Real.mk_pos.mpr ⟨c,p,0,fun i _ => h i⟩
  · obtain ⟨a,rfl⟩ := RealRepresentative x
    intro hx
    obtain ⟨c,p,N,h⟩ := Real.mk_pos.mp hx
    obtain ⟨b,H,k⟩ := RepairPrefix a N c
    refine ⟨b,k,c,p,fun i => ?_⟩
    rw [H]
    split
    · exact le_rfl
    · exact h i (by omega)

abbrev PositiveClassIff := definition_5_4_3_pos_iff

-- 129:14-21 Changing the signs of all terms exchanges the two definitions.
theorem definition_5_4_3_neg_iff (x : ℝ) : NegativeReal x ↔ x < 0 := by
  rw [← neg_pos,← PositiveClassIff]
  constructor
  · rintro ⟨a,rfl,c,p,h⟩
    exact ⟨-a,(NegateClass a).symm,c,p,fun i => by rw [CauSeq.neg_apply]; linarith [h i]⟩
  · rintro ⟨a,H,c,p,h⟩
    exact ⟨-a,by rw [← NegateClass,H,neg_neg],c,p,fun i => neg_le_neg (h i)⟩

abbrev NegativeClassIff := definition_5_4_3_neg_iff

-- 132:33-40 Every representative of a nonzero class eventually has a fixed sign with a gap.
theorem exercise_5_4_1_hint (a : Rep) (h : FormalLimit a ≠ 0) :
    ∃ c : ℚ, 0 < c ∧ ∃ N, (∀ i ≥ N, c ≤ a i) ∨ (∀ i ≥ N, a i ≤ -c) := by
  obtain ⟨e,p,_,N,H⟩ := NonzeroTailGap a h
  obtain ⟨M,K⟩ := (unpack a _ (half_pos p)).2
  let r := max N M
  have b (i) (hi : r ≤ i) := H i (le_trans (le_max_left _ _) hi)
  have t (i) (hi : r ≤ i) := abs_le.mp
    (K i (le_trans (le_max_right _ _) hi) r (le_max_right _ _))
  refine ⟨e/2,half_pos p,r,?_⟩
  rcases le_total 0 (a r) with hr|hr
  · left
    intro i hi
    have u := b r le_rfl
    rw [abs_of_nonneg hr] at u
    have l : 0 ≤ a i := by linarith [(t i hi).1]
    simpa only [abs_of_nonneg l] using b i hi
  · right
    intro i hi
    have u := b r le_rfl
    rw [abs_of_nonpos hr] at u
    have l : a i ≤ 0 := by linarith [(t i hi).2]
    have v := b i hi
    rw [abs_of_nonpos l] at v
    linarith

abbrev EventualSignedGap := exercise_5_4_1_hint

-- 132:33-40 Sign trichotomy, reversal, and closure under addition and multiplication.
theorem exercise_5_4_1 (x y : ℝ) :
    ExactlyOneOfThree (x=0) (PositiveReal x) (NegativeReal x) ∧
    (NegativeReal x ↔ PositiveReal (-x)) ∧
    (PositiveReal x → PositiveReal y → PositiveReal (x+y) ∧ PositiveReal (x*y)) := by
  refine ⟨?_,?_,?_⟩
  · rw [PositiveClassIff,NegativeClassIff]
    refine ⟨?_,fun h => h.2.ne h.1.symm,fun h => h.2.ne h.1,fun h => h.1.not_gt h.2⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    obtain ⟨a,rfl⟩ := RealRepresentative x
    obtain ⟨c,p,N,H|H⟩ := EventualSignedGap a hx
    · exact Or.inr (Or.inl (Real.mk_pos.mpr ⟨c,p,N,H⟩))
    · right; right
      rw [← neg_pos,NegateClass]
      exact Real.mk_pos.mpr ⟨c,p,N,fun i hi => by rw [CauSeq.neg_apply]; linarith [H i hi]⟩
  · rw [NegativeClassIff,PositiveClassIff,neg_pos]
  · simp only [PositiveClassIff]
    exact fun p q => ⟨add_pos p q,mul_pos p q⟩

abbrev ClassSignLaws := exercise_5_4_1

-- 129:18-23 The three basic sign assertions for arbitrary reals.
theorem proposition_5_4_4 (x y : ℝ) :
    ExactlyOneOfThree (x=0) (PositiveReal x) (NegativeReal x) ∧
    (NegativeReal x ↔ PositiveReal (-x)) ∧
    (PositiveReal x → PositiveReal y → PositiveReal (x+y) ∧ PositiveReal (x*y)) :=
  ClassSignLaws x y

abbrev RealSignRules := proposition_5_4_4

-- 129:24-28 Constant representatives preserve and reflect both signs.
theorem p129_l24 (q : ℚ) :
    (PositiveGap (fixed q) ↔ 0 < q) ∧ (NegativeGap (fixed q) ↔ q < 0) ∧
    (PositiveReal q ↔ 0 < q) ∧ (NegativeReal q ↔ q < 0) := by
  refine ⟨⟨fun h => (GapForcesSign _).1 h 0,fun p => ⟨q,p,fun _ => le_rfl⟩⟩,
    ⟨fun h => (GapForcesSign _).2 h 0,fun p => ⟨-q,neg_pos.mpr p,fun _ => (neg_neg q).ge⟩⟩,?_⟩
  simp [PositiveClassIff,NegativeClassIff]

abbrev RationalSignsPreserved := p129_l24

-- 129:31-33 The sign cases for ordinary real absolute value.
theorem definition_5_4_5 (x : ℝ) :
    (PositiveReal x → |x|=x) ∧ (NegativeReal x → |x|= -x) ∧ (x=0 → |x|=0) :=
  ⟨fun h => abs_of_pos ((PositiveClassIff x).mp h),
   fun h => abs_of_neg ((NegativeClassIff x).mp h),abs_eq_zero.mpr⟩

abbrev RealAbsoluteCases := definition_5_4_5

-- 129:34-37 Strict order is the sign of the difference; weak order includes equality.
theorem definition_5_4_6 (x y : ℝ) :
    (x > y ↔ PositiveReal (x-y)) ∧ (x < y ↔ NegativeReal (x-y)) ∧
    (x ≥ y ↔ x > y ∨ x = y) ∧ (x ≤ y ↔ x < y ∨ x = y) := by
  rw [PositiveClassIff,NegativeClassIff,sub_pos,sub_neg]
  exact ⟨Iff.rfl,Iff.rfl,by rw [ge_iff_le,le_iff_lt_or_eq,eq_comm],le_iff_lt_or_eq⟩

abbrev RealDifferenceOrder := definition_5_4_6

-- 129:38-130:6 Both strict orders and absolute value agree on rationals.
theorem p129_l38 (q r : ℚ) :
    ((q : ℝ) < r ↔ q < r) ∧ ((q : ℝ) > r ↔ q > r) ∧ |(q : ℝ)| = ↑|q| :=
  ⟨Rat.cast_lt,Rat.cast_lt,(Rat.cast_abs _).symm⟩

abbrev RationalOrderPreserved := p129_l38

-- 133:4-4 Trichotomy, reversal of notation, transitivity and translation.
theorem exercise_5_4_2 (x y z : ℝ) :
    ExactlyOneOfThree (x=y) (x<y) (x>y) ∧ (x<y ↔ y>x) ∧
    (x<y → y<z → x<z) ∧ (x<y → x+z<y+z) := by
  refine ⟨?_,Iff.rfl,lt_trans,fun h => by linarith⟩
  have h := (RealSignRules (y-x) 0).1
  rwa [PositiveClassIff,NegativeClassIff,sub_eq_zero,sub_pos,sub_neg,eq_comm] at h

abbrev RemainingOrderLaws := exercise_5_4_2

-- 130:9-12 Multiplication by a positive number preserves strict order.
theorem p130_l09 (x y z : ℝ) (h : x<y) (hz : 0<z) : x*z < y*z := by
  have p : 0 < (y-x)*z := mul_pos (sub_pos.mpr h) hz
  rwa [sub_mul,sub_pos] at p

abbrev ScaleStrictOrder := p130_l09

-- 130:7-12 The five rational order laws transfer to the completion.
theorem proposition_5_4_7 (x y z : ℝ) :
    ExactlyOneOfThree (x=y) (x<y) (x>y) ∧ (x<y ↔ y>x) ∧ (x<y → y<z → x<z) ∧
    (x<y → x+z<y+z) ∧ (x<y → 0<z → x*z<y*z) := by
  obtain ⟨a,b,c,d⟩ := RemainingOrderLaws x y z
  exact ⟨a,b,c,d,ScaleStrictOrder x y z⟩

abbrev RealOrderLaws := proposition_5_4_7

-- 130:17-22 The inverse is nonzero; a positive times a negative is negative.
theorem p130_l17 (x y : ℝ) (hx : 0<x) : x⁻¹ ≠ 0 ∧ (y<0 → x*y<0) :=
  ⟨inv_ne_zero hx.ne',mul_neg_of_pos_of_neg hx⟩

abbrev InverseSignObstructions := p130_l17

-- 130:14-25 Inversion preserves positivity and reverses comparison on the positive cone.
theorem proposition_5_4_8 (x : ℝ) (hx : 0<x) :
    0 < x⁻¹ ∧ ∀ y : ℝ, 0<y → x>y → x⁻¹ < y⁻¹ :=
  ⟨inv_pos.mpr hx,fun _ hy h => (inv_lt_inv₀ hx hy).mpr h⟩

abbrev ReversePositiveInverses := proposition_5_4_8

-- 131:4-17 A nonnegative stream cannot be equivalent to one uniformly below zero.
theorem p131_l04 (a b : Rep) (ha : ∀ i, 0 ≤ a i) (hb : NegativeGap b) :
    ¬ Equivalent a b := by
  obtain ⟨c,p,H⟩ := hb
  intro E
  obtain ⟨N,K⟩ := (E _ (half_pos p)).2
  linarith [ha N,H N,(le_abs_self _).trans (K N le_rfl)]

abbrev IncompatibleSigns := p131_l04

-- 130:29-131:17 Nonnegativity survives passage to the quotient.
theorem proposition_5_4_9 (a : Rep) (ha : ∀ i, 0 ≤ a i) : 0 ≤ FormalLimit a := by
  by_contra! h
  obtain ⟨b,hb,k⟩ := (NegativeClassIff _).mpr h
  exact IncompatibleSigns a b ha k ((SameClass _ _).mp hb.symm)

abbrev NonnegativeClass := proposition_5_4_9

-- 130:36-38 The nonnegative ray is closed; the strictly positive ray is open.
theorem p130_l36 : IsClosed (Set.Ici (0:ℝ)) ∧ IsOpen (Set.Ioi (0:ℝ)) :=
  ⟨isClosed_Ici,isOpen_Ioi⟩

abbrev TopologyOfRays := p130_l36

-- 131:18-24 Compare two classes by taking the difference of representatives.
theorem corollary_5_4_10 (a b : Rep) (h : ∀ i, b i ≤ a i) :
    FormalLimit b ≤ FormalLimit a := by
  rw [← sub_nonneg, (SubtractClasses a b).2]
  exact NonnegativeClass _ (fun i => sub_nonneg.mpr (h i))

abbrev CompareClasses := corollary_5_4_10

-- 131:25-28 Strictly separated matching entries need not give distinct classes.
theorem remark_5_4_11 :
    (∀ i, (fixed 1 - reciprocals : Rep) i < (fixed 1 + reciprocals : Rep) i) ∧
    FormalLimit (fixed 1 - reciprocals) = FormalLimit (fixed 1 + reciprocals) := by
  constructor
  · intro i
    change (1:ℚ) - harmonic i < 1 + harmonic i
    linarith [(ReciprocalTailBound i i le_rfl).1]
  · rw [← (SubtractClasses _ _).2,← AddClasses,HarmonicClassZero,sub_zero,add_zero]

abbrev StrictComparisonFails := remark_5_4_11

end Tao.Analysis1.Chapter05
