import Tao.Analysis1.Chapter07.Enumeration
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! §7.1 exercises. Products are defined without logarithms. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Finset Filter
variable {X Y : Type*}

-- 180:53-181:6 Multiply an integer interval; starting at one gives the requested finite list.
def exercise_7_1_3_interval (m n : ℤ) (a : ℤ → ℝ) :=
  ∏ i ∈ range (n+1-m).toNat, a (m+i)
abbrev IntervalProduct := exercise_7_1_3_interval

-- 180:53-181:6 The product over a finite set is the ordinary commutative product.
abbrev exercise_7_1_3_set (s : Finset X) (f : X → ℝ) := ∏ x ∈ s, f x
abbrev FiniteSetProduct := @exercise_7_1_3_set

-- 180:53-181:6 The empty product is one and each new endpoint supplies a factor.
theorem exercise_7_1_3_rec (m n : ℤ) (a : ℤ → ℝ) :
    (n < m → IntervalProduct m n a = 1) ∧
    (m-1 ≤ n → IntervalProduct m (n+1) a = IntervalProduct m n a * a (n+1)) := by
  unfold IntervalProduct exercise_7_1_3_interval
  constructor
  · intro h; simp [show (n+1-m).toNat = 0 by omega]
  · intro h
    rw [show (n+1+1-m).toNat = (n+1-m).toNat+1 by omega,prod_range_succ,
      show m+((n+1-m).toNat:ℤ) = n+1 by omega]
abbrev ProductEndpointRules := exercise_7_1_3_rec

-- 180:53-181:6 Translation, concatenation and conversion to an unordered product work without sign assumptions.
theorem exercise_7_1_3_blocks (m n p k : ℤ) (a : ℤ → ℝ) (h : m ≤ n) (hp : n < p) :
    IntervalProduct m n a = IntervalProduct (m+k) (n+k) (fun j => a (j-k)) ∧
    IntervalProduct m n a * IntervalProduct (n+1) p a = IntervalProduct m p a ∧
    IntervalProduct m n a = ∏ i ∈ Icc m n, a i := by
  refine ⟨?_,?_,?_⟩
  · unfold IntervalProduct exercise_7_1_3_interval
    rw [show n+k+1-(m+k)=n+1-m by omega]
    exact prod_congr rfl fun i _ => congrArg a (by omega)
  · apply InductFromIntegerEndpoint n (fun q => IntervalProduct m n a *
      IntervalProduct (n+1) q a = IntervalProduct m q a) _ _ p hp.le
    · rw [(ProductEndpointRules (n+1) n a).1 (by omega),mul_one]
    · intro q hq ih
      rw [(ProductEndpointRules (n+1) q a).2 (by omega),
        (ProductEndpointRules m q a).2 (by omega),← mul_assoc,ih]
  · refine prod_bij (fun i _ => m+(i:ℤ)) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
    · intros; omega
    · intro j hj; rw [mem_Icc] at hj
      exact ⟨(j-m).toNat,mem_range.mpr (by omega),by omega⟩
abbrev ProductBlockRules := exercise_7_1_3_blocks

-- 180:53-181:6 Pointwise multiplication, constant factors, absolute values and order on the original interval.
theorem exercise_7_1_3_laws (m n : ℤ) (a b : ℤ → ℝ) (c : ℝ) :
    IntervalProduct m n (fun i => a i*b i) = IntervalProduct m n a * IntervalProduct m n b ∧
    IntervalProduct m n (fun i => c*a i) = c^(n+1-m).toNat * IntervalProduct m n a ∧
    |IntervalProduct m n a| = IntervalProduct m n (fun i => |a i|) ∧
    ((∀ i, m ≤ i → i ≤ n → 0 ≤ a i ∧ a i ≤ b i) → IntervalProduct m n a ≤ IntervalProduct m n b) := by
  unfold IntervalProduct exercise_7_1_3_interval
  refine ⟨prod_mul_distrib,by simp [prod_mul_distrib],abs_prod _ _,fun H => ?_⟩
  apply Finset.prod_le_prod
  · intro i hi; rw [mem_range] at hi; exact (H _ (by omega) (by omega)).1
  · intro i hi; rw [mem_range] at hi; exact (H _ (by omega) (by omega)).2
abbrev IntervalProductLaws := exercise_7_1_3_laws

-- 180:53-181:6 Enumeration, substitution and both orders of iteration are valid for arbitrary real products.
theorem exercise_7_1_3_substitution [Fintype X] [Fintype Y] (g : Y ≃ X) (f : X → ℝ) :
    (∏ x, f x) = ∏ y, f (g y) := (g.prod_comp f).symm
abbrev ProductSubstitution := @exercise_7_1_3_substitution

-- 180:53-181:6 Missing or repeating a factor can change a product even when the factors are positive.
theorem exercise_7_1_3_counterexample :
    let e : Fin 2 → Fin 1 := fun _ => 0
    let f : Fin 1 → Fin 2 := fun _ => 0
    (Function.Surjective e ∧ ¬Function.Injective e ∧
      (∏ i : Fin 2, (fun _ : Fin 1 => (2:ℝ)) (e i)) ≠ ∏ _i : Fin 1, (2:ℝ)) ∧
    (Function.Injective f ∧ ¬Function.Surjective f ∧
      (∏ i : Fin 1, (fun _ : Fin 2 => (2:ℝ)) (f i)) ≠ ∏ _i : Fin 2, (2:ℝ)) := by
  refine ⟨⟨fun y => ⟨0,Subsingleton.elim _ _⟩,fun hi => (by decide : (0:Fin 2) ≠ 1)
    (hi rfl),by norm_num⟩,fun _ _ _ => Subsingleton.elim _ _,?_,by norm_num⟩
  intro hs
  exact (by decide : (0:Fin 2) ≠ 1) (hs 1).choose_spec
abbrev ProductSubstitutionObstructions := exercise_7_1_3_counterexample

-- 180:53-181:6 Multiply rows or columns of any rectangle, including the empty ones.
theorem exercise_7_1_3_fubini (s : Finset X) (t : Finset Y) (f : X × Y → ℝ) :
    (∏ x ∈ s, ∏ y ∈ t, f (x,y)) = (∏ z ∈ s ×ˢ t, f z) ∧
    (∏ z ∈ s ×ˢ t, f z) = ∏ y ∈ t, ∏ x ∈ s, f (x,y) :=
  ⟨(prod_product s t f).symm,prod_product_right s t f⟩
abbrev ProductByRowsOrColumns := @exercise_7_1_3_fubini

-- 180:53-181:6 Products split over disjoint unions and multiply pointwise; scaling contributes a power and absolute values give equality.
theorem exercise_7_1_3 [DecidableEq X] (s t : Finset X) (f g : X → ℝ) (c : ℝ) :
    FiniteSetProduct ∅ f = 1 ∧ (∀ x, FiniteSetProduct {x} f = f x) ∧
    (Disjoint s t → FiniteSetProduct (s ∪ t) f = FiniteSetProduct s f * FiniteSetProduct t f) ∧
    FiniteSetProduct s (fun i => f i*g i) = FiniteSetProduct s f * FiniteSetProduct s g ∧
    FiniteSetProduct s (fun i => c*f i) = c^s.card * FiniteSetProduct s f ∧
    |FiniteSetProduct s f| = FiniteSetProduct s (fun i => |f i|) ∧
    ((∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → FiniteSetProduct s f ≤ FiniteSetProduct s g) :=
  ⟨prod_empty,prod_singleton f,fun hd => prod_union hd,prod_mul_distrib,
    by simp [FiniteSetProduct,exercise_7_1_3_set,prod_mul_distrib],abs_prod s f,
    fun h k => prod_le_prod h k⟩
abbrev ProductLawsWithSigns := @exercise_7_1_3

-- 181:4-6 Constant two-entry lists refute unrestricted order, additive linearity and single-factor scaling.
theorem exercise_7_1_3_hint :
    let P := fun x : ℝ => ∏ _i : Fin 2, x
    ((-1:ℝ) ≤ 0 ∧ P (-1) > P 0) ∧ P (1+1) ≠ P 1 + P 1 ∧ P (2*1) ≠ 2*P 1 ∧
    P 0 = 0 ∧ P (-1) = 1 := by norm_num
abbrev ProductsNeedSignCare := exercise_7_1_3_hint

-- 181:7-9 Factorials take natural arguments, including zero.
abbrev exercise_7_1_4_factorial := Nat.factorial
abbrev FactorialByRecursion := exercise_7_1_4_factorial

-- 181:7-9 The recurrence puts the new factor on the right.
theorem exercise_7_1_4_rec (n : ℕ) :
    FactorialByRecursion 0 = 1 ∧ FactorialByRecursion (n+1) = FactorialByRecursion n * (n+1) :=
  ⟨rfl,(Nat.factorial_succ n).trans (mul_comm ..)⟩
abbrev FactorialRecursion := exercise_7_1_4_rec

-- 181:16-16 The inductive binomial identity in natural choose notation supplies the coefficients.
theorem exercise_7_1_4_hint (x y : ℝ) (n : ℕ) :
    (x+y)^n = ∑ j ∈ range (n+1), x^j*y^(n-j)*n.choose j :=
  (Commute.all x y).add_pow n
abbrev InductiveChooseExpansion := exercise_7_1_4_hint

-- 181:7-16 Convert every coefficient of the real binomial expansion to the factorial quotient.
theorem exercise_7_1_4 (x y : ℝ) (n : ℕ) :
    (x+y)^n = ∑ j ∈ range (n+1),
      (n.factorial : ℝ)/(j.factorial*(n-j).factorial)*x^j*y^(n-j) := by
  rw [InductiveChooseExpansion]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring
abbrev FactorialBinomialExpansion := exercise_7_1_4

-- 181:32-33 Insert one point at a time and apply the Chapter 6 addition law.
theorem exercise_7_1_5_hint (s : Finset X) (a : X → Stream) (L : X → ℝ)
    (h : ∀ x ∈ s, Approaches (a x) (L x)) :
    Approaches (fun i => ∑ x ∈ s, a x i) (∑ x ∈ s, L x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact SumLimit (h x (mem_insert_self ..)) (ih fun y hy => h y (mem_insert_of_mem hy))
abbrev FiniteLimitInduction := @exercise_7_1_5_hint

-- 181:17-34 At any integer start the finite sum converges to the sum of the individual limits.
theorem exercise_7_1_5 [Fintype X] (m : ℤ) (a : X → RealFrom m)
    (h : ∀ x, Converges (offsets m (a x))) :
    let b := offsets m (fun i => ∑ x, a x i)
    ∃ hb : Converges b, LimitOf b hb = ∑ x, LimitOf (offsets m (a x)) (h x) := by
  intro b
  have H : Approaches b (∑ x, LimitOf (offsets m (a x)) (h x)) :=
    exercise_7_1_5_hint univ (fun x => offsets m (a x)) _ fun x _ => Classical.choose_spec (h x)
  exact ⟨⟨_,H⟩,(LimitOfIff ..).mpr H⟩
abbrev InterchangeFiniteSumLimit := @exercise_7_1_5

end Tao.Analysis1.Chapter07
