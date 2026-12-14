import Tao.Analysis1.Chapter05.Equivalence

/-! §5.3. `Real.mk` is the quotient map on rational Cauchy streams, not a limit operator. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Filter Chapter04
open scoped Topology

-- 120:4-7 Representatives are sequences satisfying the rational anchor criterion.
abbrev definition_5_3_1_rep := CauSeq ℚ abs

abbrev Rep := definition_5_3_1_rep

def pack (a : StreamQ) (h : RationalCauchy a) : Rep := ⟨a,(AnchorCriterion a).mp h⟩

theorem unpack (a : Rep) : RationalCauchy a := (AnchorCriterion a).mpr a.isCauSeq

-- 120:4-11 The formal limit takes the class of the representative in the rational completion.
abbrev definition_5_3_1 := Real.mk

abbrev FormalLimit := definition_5_3_1

-- 120:4-11 Every real arises in this construction.
theorem definition_5_3_1_onto (x : ℝ) : ∃ a : Rep, FormalLimit a = x :=
  Real.ind_mk x (fun a => ⟨a,rfl⟩)

abbrev RealRepresentative := definition_5_3_1_onto

-- 120:7-10 Weak eventual comparisons are exactly equality in the Cauchy quotient.
theorem definition_5_3_1_eq (a b : Rep) : FormalLimit a = FormalLimit b ↔ Equivalent a b := by
  rw [FormalLimit, definition_5_3_1, Real.mk_eq]
  change (∀ e : ℚ, 0 < e → ∃ N, ∀ n ≥ N, |a n - b n| < e) ↔ _
  constructor
  · intro h e he
    obtain ⟨N,H⟩ := h e he
    exact ⟨he,N,fun n hn => (H n hn).le⟩
  · intro h e he
    obtain ⟨N,H⟩ := (h _ (half_pos he)).2
    exact ⟨N,fun n hn => (H n hn).trans_lt (half_lt_self he)⟩

abbrev SameClass := definition_5_3_1_eq

-- 127:41-42 Reflexivity, symmetry and transitivity already hold before taking classes.
theorem exercise_5_3_1 : Equivalence Equivalent := by
  refine ⟨fun a e he => ⟨he,0,fun i _ => by simpa using he.le⟩,?_,?_⟩
  · intro a b h
    exact equivSymm h
  intro a b c h k e he
  obtain ⟨N,H⟩ := (h _ (half_pos he)).2
  obtain ⟨M,K⟩ := (k _ (half_pos he)).2
  refine ⟨he,max N M,fun n hn => ?_⟩
  exact (abs_sub_le (a n) (b n) (c n)).trans <|
    (add_le_add (H n (le_trans (le_max_left _ _) hn))
      (K n (le_trans (le_max_right _ _) hn))).trans (add_halves e).le

abbrev StreamEquivalence := exercise_5_3_1

-- 120:28-43 The three equality laws for formal limits, with equality read on representatives.
theorem proposition_5_3_3 (a b c : Rep) :
    Equivalent a a ∧ (Equivalent a b → Equivalent b a) ∧
    (Equivalent a b → Equivalent b c → Equivalent a c) :=
  ⟨StreamEquivalence.refl _, StreamEquivalence.symm, StreamEquivalence.trans⟩

abbrev FormalEqualityLaws := proposition_5_3_3

-- 120:44-48 Operations on classes respect substitution of any equivalent input.
theorem p120_l44 (F : ℝ → ℝ) (a b : Rep) (h : Equivalent a b) :
    F (FormalLimit a) = F (FormalLimit b) := congrArg F ((SameClass a b).mpr h)

abbrev SubstituteClass := p120_l44

-- 120:12-20 Upper and lower decimal streams give one class.
theorem example_5_3_2 :
    FormalLimit (pack decimal DecimalIsCauchy) =
      FormalLimit (pack upperDecimal TwoDecimalStreams.2.1) :=
  (SameClass _ _).mpr TwoDecimalStreams.2.2

abbrev SameDecimalClass := example_5_3_2

-- 119:46-120:27 A formal limit is the actual limit after embedding each term.
theorem p120_l21 (a : Rep) : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 (FormalLimit a)) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨N,H⟩ := (RealCauchyBudgets _).mp (unpack a) _ (half_pos he)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (Real.mk_near_of_forall_near (f := a) ⟨N,fun j hj => H j hj n hn⟩).trans_lt
    (half_lt_self he)

abbrev FormalLimitConverges := p120_l21

-- 112:43-46 The embedding preserves distances, and every point is approached by embedded rationals.
theorem p112_l43 :
    (∀ x y : ℚ, dist (x:ℝ) (y:ℝ) = dist x y) ∧
      ∀ x : ℝ, ∃ a : StreamQ, RationalCauchy a ∧ Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x) := by
  refine ⟨Rat.dist_cast,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := RealRepresentative x
  exact ⟨a,unpack a,FormalLimitConverges a⟩

abbrev RationalCompletionMap := p112_l43

-- 113:28-40 The failed tests preclude real limits, not just rational limits.
theorem p113_l37 (a : StreamQ) (h : ¬ RationalCauchy a) :
    ¬∃ x : ℝ, Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  apply h
  apply (MetricCauchyCriterion a).mpr
  rw [Metric.cauchySeq_iff]
  simpa only [Rat.dist_cast] using Metric.cauchySeq_iff.mp hx.cauchySeq

abbrev FailedTestPrecludesLimit := p113_l37

-- 121:18-27 Two errors at the same scale give at most twice that scale.
theorem p121_l18 (a b : StreamQ) (e : ℚ) (ha : TailSteady e a) (hb : TailSteady e b) :
    TailSteady (2*e) (a+b) := by
  obtain ⟨he,N,H⟩ := ha
  obtain ⟨_,M,K⟩ := hb
  refine ⟨by positivity,max N M,fun i hi j hj => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (H i (le_of_max_le_left hi) j (le_of_max_le_left hj))
    (K i (le_of_max_le_right hi) j (le_of_max_le_right hj)))

abbrev BudgetForSums := p121_l18

-- 121:13-50 Halving the budget before adding gives closure under addition.
theorem lemma_5_3_6 (a b : StreamQ) (ha : RationalCauchy a) (hb : RationalCauchy b) :
    RationalCauchy (a+b) := by
  intro e he
  simpa only [two_mul,add_halves] using
    BudgetForSums a b _ (ha _ (half_pos he)) (hb _ (half_pos he))

abbrev SumCauchy := lemma_5_3_6

-- 121:4-7 Real addition is induced by termwise addition.
theorem definition_5_3_4 (a b : Rep) :
    FormalLimit a + FormalLimit b = FormalLimit (a+b) := Real.mk_add.symm

abbrev AddClasses := definition_5_3_4

-- 122:23-27 The zero-budget extension used here is distance invariance under translation.
theorem p122_l23 (x y z : ℚ) : |z-z| = 0 ∧ |x+z-(y+z)| = |x-y| := by simp

abbrev ExactTranslation := p122_l23

-- 122:4-31 Replacing the first summand preserves equivalence and hence the sum class.
theorem lemma_5_3_7 (a b a' : Rep) (h : FormalLimit a = FormalLimit a') :
    Equivalent (a+b : Rep) (a'+b : Rep) ∧ FormalLimit (a+b) = FormalLimit (a'+b) := by
  have t : Equivalent (a+b : Rep) (a'+b : Rep) := by
    intro e he
    obtain ⟨N,H⟩ := ((SameClass _ _).mp h e he).2
    exact ⟨he,N,fun i hi => by
      rw [CauSeq.add_apply,CauSeq.add_apply,(ExactTranslation _ _ _).2]
      exact H i hi⟩
  exact ⟨t,(SameClass _ _).mpr t⟩

abbrev SubstituteFirstSummand := lemma_5_3_7

-- 122:32-36 Commutativity on representatives gives substitution in the other summand.
theorem remark_5_3_8 (a b b' : Rep) (h : FormalLimit b = FormalLimit b') :
    a+b = b+a ∧ FormalLimit (a+b) = FormalLimit (a+b') := by
  exact ⟨add_comm _ _, by rw [add_comm a b,add_comm a b']; exact (SubstituteFirstSummand b a b' h).2⟩

abbrev SubstituteSecondSummand := remark_5_3_8

-- 127:43-44 Rational Cauchy products exist and multiplication preserves equivalence.
theorem exercise_5_3_2 (a b a' : Rep) :
    RationalCauchy (fun n => a n * b n) ∧
    (Equivalent a a' → Equivalent (a*b : Rep) (a'*b : Rep)) := by
  refine ⟨(AnchorCriterion _).mpr (a.isCauSeq.mul b.isCauSeq),fun h => (SameClass _ _).mp ?_⟩
  exact Real.mk_eq.mpr (CauSeq.mul_equiv_mul (Real.mk_eq.mp ((SameClass _ _).mpr h))
    (Setoid.refl b))

abbrev ProductOnRepresentatives := exercise_5_3_2

-- 122:39-41 Real multiplication is induced by termwise multiplication.
theorem definition_5_3_9 (a b : Rep) :
    FormalLimit a * FormalLimit b = FormalLimit (a*b) := Real.mk_mul.symm

abbrev MultiplyClasses := definition_5_3_9

-- 122:44-55 The product exists for every pair, and substituting an equal first factor preserves it.
theorem proposition_5_3_10 (a b a' : Rep) :
    RationalCauchy (fun n => a n * b n) ∧
    (FormalLimit a = FormalLimit a' → FormalLimit (a*b) = FormalLimit (a'*b)) :=
  ⟨(ProductOnRepresentatives a b a').1,fun h => (SameClass _ _).mpr
    ((ProductOnRepresentatives a b a').2 ((SameClass _ _).mp h))⟩

abbrev RealProductWellDefined := proposition_5_3_10

-- 122:56-57 Equal second factors give equal products.
theorem p122_l56 (a b b' : Rep) (h : FormalLimit b = FormalLimit b') :
    FormalLimit (a*b) = FormalLimit (a*b') := by
  rw [mul_comm a b,mul_comm a b']
  exact (RealProductWellDefined b a b').2 h

abbrev SubstituteSecondFactor := p122_l56

def fixed (q : ℚ) : Rep := CauSeq.const abs q
def reciprocals : Rep := pack harmonic HarmonicCauchy
def affine (c d : ℚ) : Rep := fixed c + fixed d * reciprocals

-- 121:8-9 Adding the two affine reciprocal sequences produces coefficients three and four.
theorem example_5_3_5 :
    (∀ c d n, affine c d n = c + d/((n:ℚ)+1)) ∧
    FormalLimit (affine 1 1) + FormalLimit (affine 2 3) = FormalLimit (affine 3 4) := by
  have H (c d : ℚ) (n : ℕ) : affine c d n = c + d/((n:ℚ)+1) := by
    change c+d*(1/((n:ℚ)+1)) = _
    ring
  refine ⟨H,?_⟩
  rw [AddClasses]
  apply congrArg FormalLimit
  apply CauSeq.ext
  intro n
  rw [CauSeq.add_apply,H,H,H]
  ring

abbrev AffineReciprocalSum := example_5_3_5

-- 122:58-59 Embed a rational as its constant stream.
theorem p122_l58 (q : ℚ) : FormalLimit (fixed q) = (q:ℝ) := Real.mk_const

abbrev ConstantClass := p122_l58

-- 122:59-123:4 Constant halves give the real half.
theorem p122_l59 : FormalLimit (fixed 0.5) = 0.5 := by rw [ConstantClass]; norm_num

abbrev HalfClass := p122_l59

-- 123:5-14 Addition and multiplication commute with the embedding.
theorem p123_l05 (a b : ℚ) :
    FormalLimit (fixed a) + FormalLimit (fixed b) = FormalLimit (fixed (a+b)) ∧
    FormalLimit (fixed a) * FormalLimit (fixed b) = FormalLimit (fixed (a*b)) := by
  simp [ConstantClass]

abbrev EmbeddedArithmetic := p123_l05

-- 127:45-48 Equality of constants reflects rational equality, both for classes and equivalence.
theorem exercise_5_3_3 (a b : ℚ) :
    (a = b ↔ FormalLimit (fixed a) = FormalLimit (fixed b)) ∧
      (Equivalent (fixed a) (fixed b) ↔ a = b) := by
  rw [← SameClass,ConstantClass,ConstantClass]
  simp

abbrev ConstantClassesInjective := exercise_5_3_3

-- 123:15-20 Negation by minus one agrees with rational negation.
theorem p123_l15 (x : ℝ) (q : ℚ) :
    -x = (-1)*x ∧ -q = (-1)*q ∧ FormalLimit (fixed (-q)) = -FormalLimit (fixed q) := by
  simp [ConstantClass]

abbrev NegationByMinusOne := p123_l15

-- 123:20-23 Negation descends from the termwise operation.
theorem p123_l22 (a : Rep) : -FormalLimit a = FormalLimit (-a) := Real.mk_neg.symm

abbrev NegateClass := p123_l22

-- 123:23-27 Subtraction is addition of the negative and acts termwise.
theorem p123_l23 (a b : Rep) :
    FormalLimit a - FormalLimit b = FormalLimit a + -FormalLimit b ∧
    FormalLimit a - FormalLimit b = FormalLimit (a-b) := by
  simp only [sub_eq_add_neg,NegateClass,AddClasses,and_self]

abbrev SubtractClasses := p123_l23

-- 123:33-39 Distribute on rational terms before passing to the quotient.
theorem p123_l33 (a b c : Rep) :
    FormalLimit a * (FormalLimit b + FormalLimit c) =
      FormalLimit a * FormalLimit b + FormalLimit a * FormalLimit c := by
  rw [AddClasses,MultiplyClasses,MultiplyClasses,MultiplyClasses,AddClasses,mul_add]

abbrev DistributeBeforeQuotient := p123_l33

-- 123:31-39 All nine ring laws, including both sides of the identity and inverse laws.
theorem proposition_5_3_11 (x y z : ℝ) :
    x+y = y+x ∧ (x+y)+z = x+(y+z) ∧ (x+0=x ∧ 0+x=x) ∧ (x+ -x=0 ∧ -x+x=0) ∧
    x*y = y*x ∧ (x*y)*z = x*(y*z) ∧ (x*1=x ∧ 1*x=x) ∧
    x*(y+z) = x*y+x*z ∧ (y+z)*x = y*x+z*x := by
  obtain ⟨a,rfl⟩ := RealRepresentative x
  obtain ⟨b,rfl⟩ := RealRepresentative y
  obtain ⟨c,rfl⟩ := RealRepresentative z
  exact ⟨add_comm _ _,add_assoc _ _ _,⟨add_zero _,zero_add _⟩,
    ⟨add_neg_cancel _,neg_add_cancel _⟩,mul_comm _ _,mul_assoc _ _ _,⟨mul_one _,one_mul _⟩,
    DistributeBeforeQuotient a b c,add_mul _ _ _⟩

abbrev RealRingLaws := proposition_5_3_11

-- 128:4-13 Equivalent sequences inherit boundedness without a Cauchy hypothesis.
theorem exercise_5_3_4 (a b : StreamQ) (ha : HasBound ℕ a) (h : Equivalent a b) :
    HasBound ℕ b := (TransferBoundedness a b 1 (h 1 zero_lt_one)).mp ha

abbrev EquivalentBounded := exercise_5_3_4

-- 128:14-14 The reciprocal stream has formal limit zero.
theorem exercise_5_3_5 : FormalLimit reciprocals = 0 := by
  rw [← Real.mk_zero]
  apply (SameClass reciprocals 0).mpr
  intro e he
  obtain ⟨N,H⟩ := SmallMeshes e he
  refine ⟨he,N,fun n hn => ?_⟩
  change |harmonic n - 0| ≤ e
  rw [sub_zero,abs_of_pos (ReciprocalTailBound N n hn).1]
  exact (H n hn).1.le

abbrev HarmonicClassZero := exercise_5_3_5

end Tao.Analysis1.Chapter05
