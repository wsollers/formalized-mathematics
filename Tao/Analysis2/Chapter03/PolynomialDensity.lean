import Tao.Analysis2.Chapter03.WeierstrassApproximation
import Tao.Analysis2.Chapter03.PolynomialMoments
import Tao.Analysis2.Chapter03.TermwiseDifferentiation
import Tao.Analysis2.Chapter03.CompleteFunctions

/-! Polynomial density, the sequential form of Theorem 3.8.3 and Exercise 3.8.8
(PDF 72, 78). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set
open scoped Classical

variable {a b ε : ℝ} {f : ℝ → ℝ}

def boundedRestriction (hf : ContinuousOn f (Icc a b)) :
    ↥(BoundedFunctions ↥(Icc a b) RealDistance) :=
  ⟨fun x => f x,compactSegmentBounded hf⟩

theorem theorem_3_8_3_metric (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ (P : ℝ → ℝ) (hp : PolynomialOn (Icc a b) P),
      UniformDistance RealDistance (boundedRestriction (p072_l24 hp)) (boundedRestriction hf) ≤ ε := by
  obtain ⟨P,hp,h⟩ := theorem_3_8_3 hf hε
  exact ⟨P,hp,uniformDistanceLe hε.le (fun x => h x x.property)⟩

abbrev WeierstrassUniformDistance := @theorem_3_8_3_metric

def p072_l24_space (a b : ℝ) : Set ↥(BoundedFunctions ↥(Icc a b) RealDistance) :=
  {u | ∃ (P : ℝ → ℝ) (hp : PolynomialOn (Icc a b) P), u = boundedRestriction (p072_l24 hp)}

abbrev PolynomialSpace := p072_l24_space

theorem polynomialSubspace (a b : ℝ) : PolynomialSpace a b ⊆
    BoundedContinuousFunctions (dist : ↥(Icc a b) → ↥(Icc a b) → ℝ) RealDistance := by
  rintro _ ⟨P,hp,rfl⟩
  exact continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp (p072_l24 hp))

theorem p072_l27 (a b : ℝ) :
    ClosureOf (UniformDistance RealDistance) (PolynomialSpace a b) =
      BoundedContinuousFunctions (dist : ↥(Icc a b) → ↥(Icc a b) → ℝ) RealDistance := by
  ext u
  constructor
  · intro hu
    obtain ⟨F,hF,ht⟩ := (proposition_1_2_10 (exercise_3_4_1 _ example_1_1_4) _ u).2.mp hu
    exact corollary_3_3_2 example_1_1_4 ((proposition_3_4_4 example_1_1_4 F u).mp ht)
      (fun n hn => polynomialSubspace a b (hF n hn))
  · intro hu ε hε
    let f (x : ℝ) := if h : x ∈ Icc a b then u.val ⟨x,h⟩ else 0
    have he : (Icc a b).restrict f = u.val := by
      funext x
      change f x = u.val x
      rw [show f x = u.val ⟨x.val,x.property⟩ from dif_pos x.property]
    have hf : ContinuousOn f (Icc a b) := by
      rw [continuousOn_iff_continuous_restrict,he]
      exact continuousBridge.mp hu
    have hu' : boundedRestriction hf = u := Subtype.ext he
    obtain ⟨P,hp,hd⟩ := theorem_3_8_3_metric hf (half_pos hε)
    rw [hu'] at hd
    exact ⟨_,hd.trans_lt (half_lt_self hε),P,hp,rfl⟩

abbrev PolynomialSpaceDense := p072_l27

theorem p072_l30 (hf : ContinuousOn f (Icc a b)) :
    ∃ P : ℕ → ℝ → ℝ, (∀ n, PolynomialOn (Icc a b) (P n)) ∧ UniformOnSet (Icc a b) P f := by
  have h (n : ℕ) := theorem_3_8_3 hf (show 0 < 1/((n:ℝ)+1) by positivity)
  choose P hp he using h
  refine ⟨P,hp,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N+1,by omega,fun n hn x => (he n x x.property).trans_lt ?_⟩
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (show N ≤ n by omega)) 1)) hN

abbrev UniformPolynomialSequence := @p072_l30

theorem exercise_3_8_8 (hf : ContinuousOn f (Icc 0 1))
    (moments : ∀ n : ℕ, RiemannArea (fun x => f x*x^n) 0 1 0) :
    ∀ x ∈ Icc (0:ℝ) 1, f x = 0 := by
  obtain ⟨P, polynomial, approximates⟩ := p072_l30 hf
  have products : UniformOnSet (Icc 0 1) (fun n x => f x * P n x) (fun x => f x*f x) := by
    obtain ⟨M, _, bound⟩ := compactBound ((compactBridge (Icc (0:ℝ) 1)).mpr isCompact_Icc)
      (continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp hf))
    intro ε hε
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε M
    obtain ⟨N, hN, near⟩ := approximates η hη
    refine ⟨N, hN, fun n hn x => ?_⟩
    change |f x * P n x - f x * f x| < ε
    rw [← mul_sub, abs_mul, mul_comm]
    exact (mul_le_mul (near n hn x).le (bound x) (abs_nonneg _) hη.le).trans_lt
      (by rwa [mul_comm])
  have zero (n : ℕ) (_ : 0 < n) : ClosedIntervalArea (fun x => f x * P n x) 0 1 0 := by
    rw [ClosedIntervalArea, if_pos zero_le_one]
    exact exercise_3_8_8_hint moments (polynomial n)
  obtain ⟨A, square, limit⟩ := theorem_3_6_1 (s := fun _ => 0) zero products
  have vanishes : A = 0 := proposition_1_1_20 example_1_1_4 limit
    (fun ε hε => ⟨1, le_rfl, fun _ _ => (example_1_1_4.self _).trans_le hε.le⟩)
  rw [ClosedIntervalArea, if_pos zero_le_one, vanishes] at square
  -- A nonzero value would place a rectangle of positive area below f².
  intro x hx
  by_contra nonzero
  have positive := square.positiveAt zero_lt_one (hf.mul hf) (fun _ _ => mul_self_nonneg _)
    hx (mul_self_pos.mpr nonzero)
  exact lt_irrefl _ positive

abbrev VanishingMomentsForceZero := @exercise_3_8_8

end

end Tao.Analysis2.Chapter03
