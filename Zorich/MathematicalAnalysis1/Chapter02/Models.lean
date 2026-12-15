import Zorich.MathematicalAnalysis1.Chapter02.OrderProblems
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.Prod.Lex

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Polynomial

def quadratic (n : ℕ) : Set ℝ := range (fun z : ℚ × ℚ => (z.1 : ℝ) + z.2*√n)

lemma containsRat (n : ℕ) (r : ℚ) : (r : ℝ) ∈ quadratic n := ⟨(r,0),by simp⟩

-- 89:37-40 exercise QuadraticOrder | Induced linear order and Archimedean cells; a missing point splits the countable carrier.
theorem exercise_2_2_21_a (n : ℕ) (hn : ¬ IsSquare n) :
    Irrational (√(n : ℝ)) ∧ Nonempty (LinearOrder (quadratic n)) ∧
    (∀ x ∈ quadratic n, ∀ h ∈ quadratic n, 0 < h →
      ∃! k : ℤ, ((k : ℝ)-1)*h ≤ x ∧ x < k*h) ∧
    ∃ X Y : Set ℝ, X ⊆ quadratic n ∧ Y ⊆ quadratic n ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ Y, x < y) ∧ ¬ ∃ c ∈ quadratic n, c ∈ upperBounds X ∧ c ∈ lowerBounds Y := by
  have small : (quadratic n).Countable := countable_range _
  obtain ⟨z,hz⟩ : ∃ z, z ∉ quadratic n := by
    by_contra! h
    exact Cardinal.not_countable_real (small.mono fun x _ => h x)
  obtain ⟨a,_,l⟩ := exists_rat_btwn (show z-1 < z by linarith)
  obtain ⟨b,u,_⟩ := exists_rat_btwn (show z < z+1 by linarith)
  refine ⟨irrational_sqrt_natCast_iff.mpr hn,⟨inferInstance⟩,fun x _ h _ => arch_2_2_6 x h,
    quadratic n ∩ Iio z,quadratic n ∩ Ioi z,inter_subset_left,inter_subset_left,
    ⟨a,containsRat _ _,l⟩,⟨b,containsRat _ _,u⟩,fun _ h _ k => lt_trans h.2 k.2,?_⟩
  rintro ⟨c,hc,A,B⟩
  rcases lt_or_gt_of_ne (show c ≠ z from fun e => hz (e ▸ hc)) with h|h
  · obtain ⟨r,a,b⟩ := exists_rat_btwn h
    exact a.not_ge (A ⟨containsRat _ _,b⟩)
  · obtain ⟨r,a,b⟩ := exists_rat_btwn h
    exact b.not_ge (B ⟨containsRat _ _,a⟩)

def lexLe (x y : ℚ × ℚ) := x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 ≤ y.1)
def quadMul (n : ℕ) (x y : ℚ × ℚ) := (x.1*y.1+n*x.2*y.2,x.1*y.2+x.2*y.1)

-- 89:37-44 claim QuadraticCoordinates | The coefficient pair is unique, and its two arithmetic rules are exactly the inherited real operations.
theorem p089_l42 (n : ℕ) (hn : ¬ IsSquare n) :
    let eval := fun x : ℚ × ℚ => (x.1 : ℝ) + x.2*√n
    Function.Injective eval ∧ range eval = quadratic n ∧
    (∀ x y, eval (x+y) = eval x + eval y) ∧ ∀ x y, eval (quadMul n x y) = eval x * eval y := by
  intro eval
  refine ⟨?_,rfl,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    dsimp [eval] at h
    have e : b = d := by
      by_contra k
      apply (irrational_sqrt_natCast_iff.mpr hn).ne_rat ((c-a)/(b-d))
      push_cast
      rw [eq_div_iff (by exact_mod_cast sub_ne_zero.mpr k)]
      linarith
    subst d
    have t : a = c := by exact_mod_cast add_right_cancel h
    rw [t]
  · intro x y
    simp [eval] <;> ring
  · intro x y
    dsimp [eval,quadMul]
    push_cast
    linear_combination -(x.2 : ℝ)*y.2 * Real.sq_sqrt (Nat.cast_nonneg n)

-- 89:41-44 exercise LexicographicFailure | Lexicographic order respects translations but not products, Archimedes or separation.
theorem exercise_2_2_21_b (n : ℕ) :
    (∀ x y z, (lexLe x y ∨ lexLe y x) ∧ (lexLe x y → lexLe y x → x = y) ∧
      (lexLe x y → lexLe y z → lexLe x z) ∧ (lexLe x y → lexLe (x+z) (y+z))) ∧
    (∃ x, lexLe 0 x ∧ ¬ lexLe 0 (quadMul n x x)) ∧
    (∀ i : ℤ, ¬ lexLe (0,1) (i,0)) ∧
    (¬ ∃ c, (∀ a : ℚ, lexLe (a,0) c) ∧ (∀ b : ℚ, 0 < b → lexLe c (0,b))) := by
  refine ⟨?_,⟨(-1,1),by norm_num [lexLe,quadMul]⟩,by simp [lexLe],?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    simp [lexLe]
    grind
  · rintro ⟨⟨a,b⟩,l,u⟩
    have h := l (a+1)
    simp only [lexLe] at h
    have p : 0 < b := by rcases h with h|h <;> linarith
    rcases u (b/2) (by linarith) with h|h
    · change b < b/2 at h; linarith
    · have : b = b/2 := h.1
      linarith

def strictCone {R : Type*} [Ring R] (P : R → Prop) :=
  (¬ P 0) ∧ (∀ x, x ≠ 0 → P x ∨ P (-x)) ∧
  (∀ x y, P x → P y → P (x+y)) ∧ (∀ x y, P x → P y → P (x*y))

-- 89:45-56 claim OrderFromCone | The prescribed strict relation is trichotomous, transitive, translation invariant and positive-product closed.
theorem p089_l45 {R : Type*} [CommRing R] (P : R → Prop) (h : strictCone P) :
    let lt := fun x y : R => P (y-x)
    (∀ x, ¬ lt x x) ∧ (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
    (∀ x y z, lt x y → lt y z → lt x z) ∧ (∀ x y z, lt (x+z) (y+z) ↔ lt x y) ∧
    ∀ x y, lt 0 x → lt 0 y → lt 0 (x*y) := by
  intro lt
  refine ⟨fun x => by simpa [lt] using h.1,fun x y e => ?_,fun x y z a b => ?_,
    fun x y z => by simp [lt],?_⟩
  · simpa [lt] using h.2.1 (y-x) (sub_ne_zero.mpr e.symm)
  · change P (z-x)
    rw [show z-x = (y-x)+(z-y) by ring]
    exact h.2.2.1 _ _ a b
  · simpa [lt] using h.2.2.2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- 89:45-48 exercise PolynomialOrder | The strict positive cone for ordering polynomials by the sign of the highest coefficient.
theorem exercise_2_2_21_c : strictCone (fun p : K[X] => 0 < p.leadingCoeff) := by
  refine ⟨by simp,?_,?_,?_⟩
  · intro p hp
    change 0 < p.leadingCoeff ∨ 0 < (-p).leadingCoeff
    rw [leadingCoeff_neg,neg_pos]
    exact (lt_or_gt_of_ne (mt leadingCoeff_eq_zero.mp hp)).symm
  · intro p q h k
    rcases lt_trichotomy p.degree q.degree with a|a|a
    · rw [leadingCoeff_add_of_degree_lt a]; exact k
    · rw [leadingCoeff_add_of_degree_eq a (add_pos h k).ne']
      exact add_pos h k
    · rw [leadingCoeff_add_of_degree_lt' a]; exact h
  · intro p q h k
    rw [leadingCoeff_mul]
    exact mul_pos h k

def positiveFraction (x : RatFunc K) := ∃ p q : K[X],
  0 < p.leadingCoeff ∧ 0 < q.leadingCoeff ∧
  x = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q

private lemma mapNZ {p : K[X]} (h : 0 < p.leadingCoeff) :
    algebraMap K[X] (RatFunc K) p ≠ 0 :=
  RatFunc.algebraMap_ne_zero (fun e => by simp [e] at h)

private lemma signedRatio (p q : K[X]) (h : 0 < p.leadingCoeff*q.leadingCoeff) :
    positiveFraction (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) := by
  rcases (mul_pos_iff.mp h) with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨p,q,a,b,rfl⟩
  · exact ⟨-p,-q,by simpa using a,by simpa using b,by simp⟩

-- 89:49-56 exercise RationalFunctionOrder | Positive quotient cone, representative-independent leading sign, and an element above every integer.
theorem exercise_2_2_21_d (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    strictCone (positiveFraction (K := K)) ∧
    (∀ p q : K[X], q ≠ 0 → (positiveFraction (algebraMap K[X] (RatFunc K) p /
      algebraMap K[X] (RatFunc K) q) ↔ 0 < p.leadingCoeff*q.leadingCoeff)) ∧
    ∃ t : RatFunc K, ∀ n : ℕ, positiveFraction (t-(n : RatFunc K)) := by
  let f := algebraMap K[X] (RatFunc K)
  have c := exercise_2_2_21_c (K := K)
  have cone : strictCone (positiveFraction (K := K)) := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨p,q,a,b,e⟩
      exact div_ne_zero (mapNZ a) (mapNZ b) e.symm
    · intro x hx
      have hq := RatFunc.denom_ne_zero x
      have hn : x.num ≠ 0 := fun e => hx (by simpa [e] using (RatFunc.num_div_denom x).symm)
      have t := mul_ne_zero (mt leadingCoeff_eq_zero.mp hn) (mt leadingCoeff_eq_zero.mp hq)
      rw [← RatFunc.num_div_denom x]
      rcases lt_or_gt_of_ne t with a|a
      · right; rw [← neg_div,← map_neg]; apply signedRatio; simpa [leadingCoeff_neg] using a
      · exact Or.inl (signedRatio _ _ a)
    · rintro _ _ ⟨p,q,a,b,rfl⟩ ⟨r,s,d,e,rfl⟩
      exact ⟨p*s+q*r,q*s,c.2.2.1 _ _ (c.2.2.2 _ _ a e) (c.2.2.2 _ _ b d),
        c.2.2.2 _ _ b e,by rw [div_add_div _ _ (mapNZ b) (mapNZ e),map_add,map_mul,map_mul,map_mul]⟩
    · rintro _ _ ⟨p,q,a,b,rfl⟩ ⟨r,s,d,e,rfl⟩
      exact ⟨p*r,q*s,c.2.2.2 _ _ a d,c.2.2.2 _ _ b e,by rw [map_mul,map_mul,div_mul_div_comm]⟩
  refine ⟨cone,?_,f X,fun n => ?_⟩
  · intro p q hq
    refine ⟨fun h => ?_,signedRatio p q⟩
    rcases lt_trichotomy 0 (p.leadingCoeff*q.leadingCoeff) with a|a|a
    · exact a
    · have e := leadingCoeff_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_right
        (mt leadingCoeff_eq_zero.mp hq))
      exact (cone.1 (by simpa [e] using h)).elim
    · have u := signedRatio (-p) q (by simpa [leadingCoeff_neg] using a)
      rw [map_neg,neg_div] at u
      exact (cone.1 (by simpa using cone.2.2.1 _ _ h u)).elim
  · exact ⟨X-C (n : K),1,by rw [leadingCoeff_X_sub_C]; exact zero_lt_one,by simp,by simp [f]⟩

-- 90:4-6 definition ModularArithmetic | Remainder arithmetic modulo n.
abbrev p090_l04 (n : ℕ) := ZMod n

-- 90:7-9 exercise CompositeZeroDivisors | A proper factorization supplies nonzero factors with zero product, defeating cancellation.
theorem exercise_2_2_22_a (n : ℕ) (hn : 1 < n) (h : ¬ n.Prime) :
    ∃ x y : ZMod n, x ≠ 0 ∧ y ≠ 0 ∧ x*y = 0*y := by
  obtain ⟨m,d,a,b⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp h
  refine ⟨m,n/m,?_,?_,?_⟩
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) b
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos b.le (by omega)) (Nat.div_lt_self (by omega) a)
  · rw [← Nat.cast_mul,Nat.mul_div_cancel' d,zero_mul,ZMod.natCast_eq_zero_iff]

-- 90:10-11 exercise PrimeField | A prime modulus gives a field with no zero divisors.
theorem exercise_2_2_22_b (p : ℕ) [Fact p.Prime] :
    Nonempty (Field (ZMod p)) ∧ NoZeroDivisors (ZMod p) := ⟨⟨inferInstance⟩,inferInstance⟩

-- 90:12-13 exercise NoFiniteOrderedField | A compatible linear order would force characteristic zero.
theorem exercise_2_2_22_c (p : ℕ) [hp : Fact p.Prime] [LinearOrder (ZMod p)] :
    ¬ IsStrictOrderedRing (ZMod p) := by
  intro h
  letI := h
  exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ZMod p) ≠ 0)
    ((ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl)

variable {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
variable (f : K → L) (a : ∀ x y, f (x+y) = f x+f y) (m : ∀ x y, f (x*y) = f x*f y)

include a in
-- 90:14-17 exercise PreserveZero | Additivity forces zero preservation.
theorem exercise_2_2_23_a : f 0 = 0 := by
  have e := a 0 0
  rw [zero_add] at e
  exact (add_left_cancel (show f 0+f 0 = f 0+0 by simpa using e.symm))

include m in
-- 90:18-18 exercise PreserveOne | A nonzero multiplicative map preserves one.
theorem exercise_2_2_23_b (h : ∃ x, f x ≠ 0) : f 1 = 1 := by
  obtain ⟨x,hx⟩ := h
  apply mul_left_cancel₀ hx
  rw [← m,mul_one,mul_one]

def bundleMap (f : K → L) (a : ∀ x y, f (x+y) = f x+f y)
    (m : ∀ x y, f (x*y) = f x*f y) (h : ∃ x, f x ≠ 0) : K →+* L where
  toFun := f
  map_zero' := exercise_2_2_23_a f a
  map_one' := exercise_2_2_23_b f m h
  map_add' := a
  map_mul' := m

variable (F : K →+* L)

-- 90:19-20 exercise PreserveIntegers | Integer casts are fixed across the models and their order reflected.
theorem exercise_2_2_23_c (i j : ℤ) : F i = i ∧ (F i ≤ F j ↔ i ≤ j) ∧ (F i = F j ↔ i = j) := by
  simp

-- 90:21-24 exercise PreserveRationals | Division and rational casts are respected; the rational images are order-isomorphic.
theorem exercise_2_2_23_d (r s : ℚ) (i j : ℤ) (hj : j ≠ 0) :
    F ((i : K)/j) = (i : L)/j ∧ F r = r ∧ (F r ≤ F s ↔ r ≤ s) ∧
    BijOn F (range (Rat.cast : ℚ → K)) (range (Rat.cast : ℚ → L)) := by
  refine ⟨by simp,by simp,by simp,?_,F.injective.injOn,?_⟩
  · rintro _ ⟨q,rfl⟩; exact ⟨q,by simp⟩
  · rintro _ ⟨q,rfl⟩; exact ⟨q,mem_range_self q,by simp⟩

abbrev completeOrder (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : definition_2_1_1 K) : ConditionallyCompleteLinearOrder K := by
  classical
  have u := (exercise_2_2_15_b K).mp h
  have l (S : Set K) (x : S.Nonempty) (b : BddBelow S) : ∃ c, IsGLB S c := by
    obtain ⟨c,p,q⟩ := h (lowerBounds S) S b x (fun _ t _ r => t r)
    exact ⟨c,q,p⟩
  let sup (S : Set K) := if t : S.Nonempty ∧ BddAbove S then (u S t.1 t.2).choose else 0
  let inf (S : Set K) := if t : S.Nonempty ∧ BddBelow S then (l S t.1 t.2).choose else 0
  exact { (inferInstance : LinearOrder K), LinearOrder.toLattice with
    sSup := sup
    sInf := inf
    isLUB_csSup := fun S x b => by
      change IsLUB S (sup S)
      unfold sup
      rw [dif_pos (And.intro x b)]
      exact (u S x b).choose_spec
    isGLB_csInf := fun S x b => by
      change IsGLB S (inf S)
      unfold inf
      rw [dif_pos (And.intro x b)]
      exact (l S x b).choose_spec
    csSup_of_not_bddAbove := fun S b => by change sup S = sup ∅; simp [sup,b]
    csInf_of_not_bddBelow := fun S b => by change inf S = inf ∅; simp [inf,b] }

open ConditionallyCompleteLinearOrderedField

-- 90:25-25 exercise RealMapRigidity | Conjugation by the cut isomorphisms reduces a unital map to the real identity.
theorem exercise_2_2_23_e (h : definition_2_1_1 K) (k : definition_2_1_1 L) :
    Function.Bijective F ∧ ∀ x y, F x ≤ F y ↔ x ≤ y := by
  letI := completeOrder K h
  letI := completeOrder L k
  let i := inducedOrderRingIso K ℝ
  let j := inducedOrderRingIso L ℝ
  let g := j.toRingEquiv.toRingHom.comp (F.comp i.symm.toRingEquiv.toRingHom)
  have e (x : K) : j (F x) = i x := by
    have eq := Real.ringHom_apply g (i x)
    change j (F (i.symm (i x))) = i x at eq
    simpa only [OrderRingIso.symm_apply_apply] using eq
  refine ⟨⟨F.injective,fun y => ⟨i.symm (j y),j.injective (by change j (F _) = j y; rw [e,i.apply_symm_apply])⟩⟩,
    fun x y => ?_⟩
  calc
    _ ↔ j (F x) ≤ j (F y) := j.toOrderIso.le_iff_le.symm
    _ ↔ i x ≤ i y := by rw [e, e]
    _ ↔ _ := i.toOrderIso.le_iff_le

-- 90:26-31 exercise Categoricity | Form the rational-cut homomorphism, then apply rigidity to obtain the bijective correspondence.
theorem exercise_2_2_24 (h : definition_2_1_1 K) (k : definition_2_1_1 L) :
    ∃ g : K →+* L, Function.Bijective g ∧ ∀ x y, g x ≤ g y ↔ x ≤ y := by
  letI := completeOrder K h
  letI := completeOrder L k
  letI : Archimedean K := ConditionallyCompleteLinearOrderedField.to_archimedean
  exact ⟨(inducedOrderRingHom K L).toRingHom,exercise_2_2_23_e _ h k⟩

-- 60:19-21 claim IsomorphicModels | Repackage the arithmetic bijection as an ordered ring isomorphism.
theorem p060_l19 (h : definition_2_1_1 K) (k : definition_2_1_1 L) : Nonempty (p059_l36 K L) := by
  obtain ⟨g,b,t⟩ := exercise_2_2_24 h k
  exact ⟨{ RingEquiv.ofBijective g b with map_le_map_iff' := t _ _ }⟩

abbrev QuadraticOrder := @exercise_2_2_21_a
abbrev QuadraticCoordinates := @p089_l42
abbrev LexicographicFailure := @exercise_2_2_21_b
abbrev OrderFromCone := @p089_l45
abbrev PolynomialOrder := @exercise_2_2_21_c
abbrev RationalFunctionOrder := @exercise_2_2_21_d
abbrev ModularArithmetic := @p090_l04
abbrev CompositeZeroDivisors := @exercise_2_2_22_a
abbrev PrimeField := @exercise_2_2_22_b
abbrev NoFiniteOrderedField := @exercise_2_2_22_c
abbrev PreserveZero := @exercise_2_2_23_a
abbrev PreserveOne := @exercise_2_2_23_b
abbrev PreserveIntegers := @exercise_2_2_23_c
abbrev PreserveRationals := @exercise_2_2_23_d
abbrev RealMapRigidity := @exercise_2_2_23_e
abbrev Categoricity := @exercise_2_2_24
abbrev IsomorphicModels := @p060_l19

end
end Zorich.MathematicalAnalysis1.Chapter02
