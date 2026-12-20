import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! §1.1. Ordered fields, cuts, and approximation. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set
open scoped Pointwise

theorem p010_l18 (a b : ℝ) : (∃! s, a + b = s) ∧ (∃! p, a * b = p) :=
  ⟨⟨_, rfl, fun _ h => h.symm⟩, ⟨_, rfl, fun _ h => h.symm⟩⟩

abbrev RealOperationsAreSingleValued := p010_l18

theorem property_A (a b : ℝ) : a + b = b + a ∧ a * b = b * a :=
  ⟨add_comm .., mul_comm ..⟩

abbrev RealCommutativity := property_A

theorem property_B (a b c : ℝ) :
    a + b + c = a + (b + c) ∧ a * b * c = a * (b * c) :=
  ⟨add_assoc .., mul_assoc ..⟩

abbrev RealAssociativity := property_B

theorem property_C (a b c : ℝ) : a * (b + c) = a * b + a * c := mul_add ..

abbrev RealDistributivity := property_C

theorem property_D (a : ℝ) : (0 : ℝ) ≠ 1 ∧ a + 0 = a ∧ a * 1 = a :=
  ⟨zero_ne_one, add_zero _, mul_one _⟩

abbrev DistinctIdentities := property_D

theorem property_E (a : ℝ) : a + -a = 0 ∧ (a ≠ 0 → a * (1 / a) = 1) :=
  ⟨add_neg_cancel _, fun h => by rw [one_div, mul_inv_cancel₀ h]⟩

abbrev InverseLaws := property_E

theorem p011_l03 {K : Type*} [Field K] (a b c d : K) :
    (a + b)^2 = a^2 + 2*a*b + b^2 ∧
    (3*a + 2*b)*(4*c + 2*d) = 12*a*c + 6*a*d + 8*b*c + 4*b*d ∧
    -a = (-1)*a ∧ a*(-b) = (-a)*b ∧ (-a)*b = -(a*b) ∧
    (b ≠ 0 → d ≠ 0 → a/b + c/d = (a*d + b*c)/(b*d)) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
  intro hb hd
  field_simp
  <;> ring

abbrev FieldCalculations := @p011_l03

abbrev p011_l15 := Field

abbrev FieldStructure := p011_l15

theorem p011_l16 (x : ℝ) :
    x ∈ range ((↑) : ℚ → ℝ) ↔ ∃ m n : ℤ, n ≠ 0 ∧ x = (m : ℝ) / n := by
  have h := not_congr (irrational_iff_ne_rational x)
  unfold Irrational at h
  push Not at h
  exact h

abbrev RationalCriterion := p011_l16

theorem p011_l18 : Nonempty (Field ℚ) ∧ Nonempty (IsStrictOrderedRing ℚ) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

abbrev RationalOrderedField := p011_l18

theorem p011_l19 (K : Type*) [Field K] [Fintype K] :
    Fintype.card (ZMod 2) ≤ Fintype.card K := by
  rw [ZMod.card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

abbrev MinimumFiniteFieldSize := @p011_l19

theorem equation_1_1_1 :
    (0 : ZMod 2) + 0 = 0 ∧ (1 : ZMod 2) + 1 = 0 ∧
    (1 : ZMod 2) + 0 = 1 ∧ (0 : ZMod 2) + 1 = 1 := by decide

abbrev BinaryAddition := equation_1_1_1

theorem equation_1_1_2 :
    (0 : ZMod 2) * 0 = 0 ∧ (0 : ZMod 2) * 1 = 0 ∧
    (1 : ZMod 2) * 0 = 0 ∧ (1 : ZMod 2) * 1 = 1 := by decide

abbrev BinaryMultiplication := equation_1_1_2

theorem property_F (a b : ℝ) :
    (a = b ∧ ¬a < b ∧ ¬b < a) ∨ (a < b ∧ a ≠ b ∧ ¬b < a) ∨
    (b < a ∧ a ≠ b ∧ ¬a < b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact .inr (.inl ⟨h, h.ne, h.not_gt⟩)
  · exact .inl ⟨rfl, lt_irrefl _, lt_irrefl _⟩
  · exact .inr (.inr ⟨h, h.ne', h.not_gt⟩)

abbrev ExclusiveTrichotomy := property_F

theorem property_G (a b c : ℝ) : a < b → b < c → a < c := lt_trans

abbrev StrictTransitivity := property_G

theorem property_H (a b c : ℝ) (h : a < b) :
    a + c < b + c ∧ (0 < c → a*c < b*c) :=
  ⟨by linarith, mul_lt_mul_of_pos_right h⟩

abbrev OrderCompatibility := property_H

abbrev p011_l40 (K : Type*) [Field K] [LinearOrder K] := IsStrictOrderedRing K

abbrev OrderedFieldCondition := @p011_l40

theorem p011_l44 (a b : ℝ) :
    (a > b ↔ b < a) ∧ (a ≥ b ↔ a = b ∨ a > b) ∧ (a ≤ b ↔ a = b ∨ a < b) ∧
    (0 ≤ a → |a| = a) ∧ (a ≤ 0 → |a| = -a) :=
  ⟨Iff.rfl, by simp [le_iff_eq_or_lt, eq_comm], le_iff_eq_or_lt,
    abs_of_nonneg, abs_of_nonpos⟩

abbrev WeakOrderAndMagnitude := p011_l44

theorem theorem_1_1_1 (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le ..

abbrev ScalarTriangle := theorem_1_1_1

theorem p012_l09 (a b : ℝ) :
    ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) → |a+b| = |a|+|b|) ∧
    ((0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) → |a+b| = |(|a| - |b|)|) := by
  constructor
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]; ring
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, sub_neg_eq_add]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, show -a-b = -(a+b) by ring, abs_neg]

abbrev TriangleSignCases := p012_l09

theorem corollary_1_1_2 (a b : ℝ) :
    |(|a| - |b|)| ≤ |a - b| ∧ |(|a| - |b|)| ≤ |a + b| := by
  have h (x y : ℝ) : |(|x| - |y|)| ≤ |x-y| := by
    have p := theorem_1_1_1 (x-y) y
    have q := theorem_1_1_1 (y-x) x
    rw [sub_add_cancel] at p
    rw [sub_add_cancel, abs_sub_comm] at q
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨h a b, by simpa [sub_neg_eq_add] using h a (-b)⟩

abbrev BothReverseTriangles := corollary_1_1_2

abbrev p012_l59 := @BddAbove ℝ _

abbrev BoundedAbove := p012_l59

theorem p012_l60 (S : Set ℝ) (b : ℝ) :
    (b ∈ upperBounds S ↔ ∀ x ∈ S, x ≤ b) ∧
    (b ∈ upperBounds S → ∀ c ≥ b, c ∈ upperBounds S) :=
  ⟨⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩, fun h _ hbc _ hx => (h hx).trans hbc⟩

abbrev UpperRayOfBounds := p012_l60

theorem p012_l61 (S : Set ℝ) (b : ℝ) :
    IsLUB S b ↔ b ∈ upperBounds S ∧ ∀ c < b, ∃ x ∈ S, c < x := by
  refine ⟨fun h => ⟨h.1, fun _ => (lt_isLUB_iff h).mp⟩, ?_⟩
  rintro ⟨hb,h⟩
  refine ⟨hb, fun c hc => le_of_not_gt fun hcb => ?_⟩
  obtain ⟨x,hx,hcx⟩ := h c hcb
  exact hcx.not_ge (hc hx)

abbrev LeastUpperBoundTest := p012_l61

theorem example_1_1_1 :
    let N := ((↑) : ℤ → ℝ) '' Iio 0
    IsLUB (Iio (0 : ℝ)) 0 ∧ (0 : ℝ) ∉ Iio 0 ∧ IsGreatest N (-1) ∧
    upperBounds (Iio (0 : ℝ)) = Ici 0 ∧ upperBounds N = Ici (-1) := by
  intro N
  have h : IsGreatest N (-1) := by
    refine ⟨⟨-1, by norm_num, by norm_num⟩, ?_⟩
    rintro _ ⟨i,hi,rfl⟩
    change i < 0 at hi
    exact_mod_cast (show i ≤ -1 by omega)
  exact ⟨isLUB_Iio, lt_irrefl (0 : ℝ), h, isLUB_Iio.upperBounds_eq, h.isLUB.upperBounds_eq⟩

abbrev NegativeRealsAndIntegers := example_1_1_1

theorem p013_l16 (S : Set ℝ) :
    (S.Nonempty ↔ ∃ x, x ∈ S) ∧ (S = ∅ ↔ ∀ x, x ∉ S) :=
  ⟨Iff.rfl, Set.eq_empty_iff_forall_notMem⟩

abbrev EmptinessCriteria := p013_l16

theorem p013_l21 : ¬∃ x, IsLeast (Ioi (0 : ℝ)) x := by
  rintro ⟨x,hx,h⟩
  change 0 < x at hx
  exact (half_lt_self hx).not_ge (h (show x/2 ∈ Ioi (0 : ℝ) from half_pos hx))

abbrev NoFirstPositive := p013_l21

theorem p013_l23 : (∀ x : ℝ, x ∈ upperBounds ∅) ∧ ¬∃ b : ℝ, IsLUB ∅ b := by
  have h : ∀ x : ℝ, x ∈ upperBounds ∅ := fun _ _ hx => False.elim hx
  refine ⟨h, ?_⟩
  rintro ⟨b,hb⟩
  linarith [hb.2 (h (b-1))]

abbrev EmptyBoundObstruction := p013_l23

theorem property_I (S : Set ℝ) (hs : S.Nonempty) (hu : BddAbove S) :
    IsLUB S (sSup S) := isLUB_csSup hs hu

abbrev RealCompleteness := property_I

open scoped ConditionallyCompleteLinearOrderedField in
theorem p013_l30 (K : Type*) [Field K] [ConditionallyCompleteLinearOrder K]
    [IsStrictOrderedRing K] : Nonempty (K ≃+*o ℝ) ∧ Subsingleton (K ≃+*o ℝ) :=
  ⟨⟨ConditionallyCompleteLinearOrderedField.inducedOrderRingIso K ℝ⟩,inferInstance⟩

abbrev UniqueCompleteFieldIdentification := @p013_l30

theorem theorem_1_1_3 (S : Set ℝ) (hn : S.Nonempty) (hu : BddAbove S) (b : ℝ) :
    b = sSup S ↔ b ∈ upperBounds S ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, b-ε < x := by
  have h := property_I S hn hu
  constructor
  · rintro rfl
    exact ⟨h.1, fun _ he => (lt_isLUB_iff h).mp (sub_lt_self _ he)⟩
  · rintro ⟨hb,he⟩
    refine IsLUB.unique ((p012_l61 S b).mpr ⟨hb, ?_⟩) h
    intro c hc
    simpa using he (b-c) (sub_pos.mpr hc)

abbrev SupremumByApproximation := theorem_1_1_3

theorem p014_l16 (P : ℝ → Prop) (x : ℝ) :
    (x ∈ {y | P y} ↔ P x) ∧ (-1 : ℝ) ∈ {y | y < 0} ∧ (0 : ℝ) ∉ {y | y < 0} :=
  ⟨Iff.rfl, (neg_one_lt_zero : (-1 : ℝ) < 0), lt_irrefl (0 : ℝ)⟩

abbrev ComprehensionAndSigns := p014_l16

theorem theorem_1_1_4 (r e : ℝ) (_hr : 0 < r) (he : 0 < e) :
    ∃ n : ℤ, r < (n : ℝ)*e := by
  obtain ⟨n,h⟩ := exists_int_gt (r/e)
  exact ⟨n, (div_lt_iff₀ he).mp h⟩

abbrev IntegerMultipleExceeds := theorem_1_1_4

theorem definition_1_1_5 (S : Set ℝ) :
    Dense S ↔ ∀ a b : ℝ, a < b → ∃ x ∈ S, a < x ∧ x < b :=
  dense_iff_exists_between

abbrev IntervalDensity := definition_1_1_5

theorem theorem_1_1_6 : Dense (range ((↑) : ℚ → ℝ)) := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨q,hq,hb⟩ := exists_rat_btwn hab
  exact ⟨q, ⟨q,rfl⟩, hq, hb⟩

abbrev RationalDensity := theorem_1_1_6

theorem example_1_1_2 :
    let S : Set ℚ := {q | q^2 < 2}
    S.Nonempty ∧ BddAbove S ∧ IsLUB (((↑) : ℚ → ℝ) '' S) (√2) ∧
      (∀ u ∈ upperBounds S, ∃ v ∈ upperBounds S, √2 < (v : ℝ) ∧ v < u) ∧
      ¬∃ q, IsLUB S q := by
  intro S
  have hp : 0 < √(2 : ℝ) := by positivity
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h : IsLUB (((↑) : ℚ → ℝ) '' S) (√2) := by
    apply (p012_l61 ..).mpr
    constructor
    · rintro _ ⟨q,hq,rfl⟩
      have hq' : (q : ℝ)^2 < 2 := by exact_mod_cast (show q^2 < 2 from hq)
      nlinarith
    · intro b hb
      obtain ⟨q,hq,hu⟩ := exists_rat_btwn (max_lt hb hp)
      obtain ⟨hbq, hq0⟩ := max_lt_iff.mp hq
      have hl : (q : ℝ)^2 < 2 := by nlinarith
      exact ⟨q, ⟨q, show q^2 < 2 by exact_mod_cast hl, rfl⟩, hbq⟩
  have upper (q : ℚ) (hq : √2 ≤ (q : ℝ)) : q ∈ upperBounds S := by
    intro r hr
    exact_mod_cast (h.1 (mem_image_of_mem _ hr)).trans hq
  have step (q : ℚ) (hq : q ∈ upperBounds S) :
      ∃ v ∈ upperBounds S, √2 < (v : ℝ) ∧ v < q := by
    have hu : √2 ≤ (q : ℝ) := by
      apply h.2
      rintro _ ⟨r,hr,rfl⟩
      exact_mod_cast hq hr
    obtain ⟨v,hv,hvq⟩ := exists_rat_btwn (hu.lt_of_ne (fun e => irrational_sqrt_two ⟨q,e.symm⟩))
    exact ⟨v, upper _ hv.le, hv, by exact_mod_cast hvq⟩
  refine ⟨⟨0, show (0 : ℚ)^2 < 2 by norm_num⟩, ⟨2, upper _ ?_⟩, h, step, ?_⟩
  · norm_num
    <;> nlinarith
  · rintro ⟨q,hq⟩
    obtain ⟨v,hv,_,hvq⟩ := step _ hq.1
    exact hvq.not_ge (hq.2 hv)

abbrev RationalSquareCut := example_1_1_2

theorem p016_l08 (p q : ℚ) (hpq : p < q) :
    let t := (p : ℝ) + (√2)⁻¹ * ((q : ℝ) - p)
    Irrational t ∧ (p : ℝ) < t ∧ t < (q : ℝ) := by
  intro t
  have h : (p : ℝ) < q := by exact_mod_cast hpq
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : (1 : ℝ) < √2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hl := inv_pos.mpr (zero_lt_one.trans h1)
  have hu := inv_lt_one_of_one_lt₀ h1
  refine ⟨?_, by unfold t; nlinarith, by unfold t; nlinarith⟩
  simpa [t] using (irrational_sqrt_two.inv.mul_ratCast (sub_ne_zero.mpr hpq.ne')).ratCast_add p

abbrev IrrationalInteriorPoint := p016_l08

theorem theorem_1_1_7 : Dense {x | Irrational x} := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨p,hap,hpb⟩ := exists_rat_btwn hab
  obtain ⟨q,hpq,hqb⟩ := exists_rat_btwn hpb
  obtain ⟨hi,hl,hu⟩ := p016_l08 p q (by exact_mod_cast hpq)
  exact ⟨_, hi, hap.trans hl, hu.trans hqb⟩

abbrev IrrationalDensity := theorem_1_1_7

abbrev p016_l15 := @BddBelow ℝ _

abbrev BoundedBelow := p016_l15

theorem p016_l16 (S : Set ℝ) (a : ℝ) :
    (a ∈ lowerBounds S ↔ ∀ x ∈ S, a ≤ x) ∧
    (a ∈ lowerBounds S → ∀ b ≤ a, b ∈ lowerBounds S) ∧
    (IsGLB S a ↔ a ∈ lowerBounds S ∧ ∀ b > a, ∃ x ∈ S, x < b) := by
  refine ⟨⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩,
    fun h _ hba _ hx => hba.trans (h hx), ⟨fun h => ⟨h.1, fun _ => (isGLB_lt_iff h).mp⟩, ?_⟩⟩
  rintro ⟨ha,h⟩
  refine ⟨ha, fun b hb => le_of_not_gt fun hab => ?_⟩
  obtain ⟨x,hx,hxb⟩ := h b hab
  exact hxb.not_ge (hb hx)

abbrev GreatestLowerBoundTest := p016_l16

theorem p018_l64 (S : Set ℝ) (hn : S.Nonempty) (hl : BddBelow S) :
    BddAbove (-S) ∧ IsGLB S (-sSup (-S)) := by
  refine ⟨hl.neg,?_⟩
  simpa using (property_I (-S) hn.neg hl.neg).neg

abbrev ReflectedLowerCut := p018_l64

theorem exercise_1_1_6 (S : Set ℝ) (hn : S.Nonempty) (hl : BddBelow S) (a : ℝ) :
    IsGLB S a ↔ a ∈ lowerBounds S ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, x < a+ε := by
  have hu := (p018_l64 S hn hl).1
  have h := theorem_1_1_3 (-S) hn.neg hu (-a)
  have hb : -a ∈ upperBounds (-S) ↔ a ∈ lowerBounds S := by
    constructor
    · intro u x hx
      exact neg_le_neg_iff.mp (u (show -x ∈ -S by simpa using hx))
    · intro l x hx
      have hax := l (show -x ∈ S from hx)
      linarith
  constructor
  · intro g
    have eq := g.neg.unique (property_I _ hn.neg hu)
    refine ⟨g.1, fun ε he => ?_⟩
    obtain ⟨x,hx,lt⟩ := (h.mp eq).2 ε he
    exact ⟨-x, hx, by linarith⟩
  · rintro ⟨l,approx⟩
    have eq : -a = sSup (-S) := by
      refine h.mpr ⟨hb.mpr l, fun ε he => ?_⟩
      obtain ⟨x,hx,lt⟩ := approx ε he
      exact ⟨-x, by simpa using hx, by linarith⟩
    have g := property_I _ hn.neg hu
    rw [← eq] at g
    simpa using g.neg

abbrev ReflectionOfInfimum := exercise_1_1_6

theorem theorem_1_1_8 (S : Set ℝ) (hn : S.Nonempty) (hl : BddBelow S) (a : ℝ) :
    a = sInf S ↔ a ∈ lowerBounds S ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, x < a+ε := by
  have inf := (p018_l64 S hn hl).2
  rw [← exercise_1_1_6 S hn hl a, inf.csInf_eq hn]
  exact ⟨fun e => e.symm ▸ inf, fun h => h.unique inf⟩

abbrev InfimumByApproximation := theorem_1_1_8

theorem p016_l30 (S : Set ℝ) :
    BddBelow S ∧ BddAbove S ↔ ∃ a b : ℝ, ∀ x ∈ S, a ≤ x ∧ x ≤ b := by
  constructor
  · rintro ⟨⟨a,h⟩,⟨b,g⟩⟩
    exact ⟨a,b, fun _ hx => ⟨h hx, g hx⟩⟩
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a,fun x hx => (h x hx).1⟩,⟨b,fun x hx => (h x hx).2⟩⟩

abbrev TwoSidedBounds := p016_l30

theorem p016_l31 (S : Set ℝ) (hn : S.Nonempty) (hl : BddBelow S) (hu : BddAbove S) :
    (∃! a, IsGLB S a) ∧ (∃! b, IsLUB S b) ∧ sInf S ≤ sSup S := by
  have g := isGLB_csInf hn hl
  have l := property_I S hn hu
  obtain ⟨x,hx⟩ := hn
  exact ⟨⟨_,g,fun _ h => h.unique g⟩,⟨_,l,fun _ h => h.unique l⟩,(g.1 hx).trans (l.1 hx)⟩

abbrev UniqueOrderedEndpoints := p016_l31

end

end Trench.IntroductionToRealAnalysis.Chapter01
