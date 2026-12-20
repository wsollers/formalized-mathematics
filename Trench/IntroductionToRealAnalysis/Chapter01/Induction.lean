import Trench.IntroductionToRealAnalysis.Chapter01.RealSystem
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! §1.2. Successors, sums and products, division and factorization. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Finset

theorem theorem_1_2_1 (P : ℕ → Prop) (first : P 1)
    (step : ∀ n ≥ 1, P n → P (n+1)) (n : ℕ) (hn : 1 ≤ n) : P n := by
  induction n, hn using Nat.le_induction with
  | base => exact first
  | succ n hn ih => exact step n hn ih

abbrev PositiveInduction := theorem_1_2_1

def p020_l21 : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = x}

abbrev PositiveIntegerPoints := p020_l21

theorem peano_A : PositiveIntegerPoints.Nonempty := ⟨1,1,le_rfl,by simp⟩

abbrev CountingNonempty := peano_A

theorem peano_B (x : ℝ) (hx : x ∈ PositiveIntegerPoints) :
    ∃! y : ℝ, y ∈ PositiveIntegerPoints ∧ y = x+1 := by
  obtain ⟨n,hn,rfl⟩ := hx
  exact ⟨_,⟨⟨n+1,by omega,by simp⟩,rfl⟩,fun _ h => h.2⟩

abbrev CountingSuccessor := peano_B

theorem peano_C : (1 : ℝ) ∈ PositiveIntegerPoints ∧ ∀ x ∈ PositiveIntegerPoints, x+1 ≠ 1 := by
  refine ⟨⟨1,le_rfl,by simp⟩, ?_⟩
  rintro _ ⟨n,hn,rfl⟩
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

abbrev InitialCountingPoint := peano_C

theorem peano_D (x y : ℝ) (h : x ≠ y) : x+1 ≠ y+1 := fun e => h (add_right_cancel e)

abbrev SuccessorSeparates := peano_D

theorem peano_E (S : Set ℝ) (hs : S ⊆ PositiveIntegerPoints) (h : 1 ∈ S)
    (step : ∀ x ∈ S, x+1 ∈ S) : S = PositiveIntegerPoints := by
  refine Set.Subset.antisymm hs ?_
  rintro _ ⟨n,hn,rfl⟩
  exact theorem_1_2_1 (fun k => (k : ℝ) ∈ S) (by simpa using h)
    (fun k _ ih => by simpa using step k ih) n hn

abbrev InductiveSubsetExhausts := peano_E

theorem example_1_2_1 (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ)+1) = (n : ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

abbrev TriangularSum := example_1_2_1

theorem p021_l19 :
    (∑ i ∈ range 1, ((i : ℝ)+1)) = 1 ∧ (∑ i ∈ range 2, ((i : ℝ)+1)) = 3 ∧
      (∑ i ∈ range 3, ((i : ℝ)+1)) = 6 := by norm_num [example_1_2_1]

abbrev InitialTriangles := p021_l19

theorem p021_l29 (n : ℕ) :
    (∑ i ∈ range n, ((n : ℝ)-i)) = ∑ i ∈ range n, ((i : ℝ)+1) ∧
    (∑ i ∈ range n, ((n : ℝ)-i + (i+1))) = (n : ℝ)*(n+1) := by
  have h : ∑ i ∈ range n, ((n : ℝ)-i + (i+1)) = (n : ℝ)*(n+1) := by
    simp [show ∀ i : ℕ, (n : ℝ)-i + (i+1) = (n : ℝ)+1 from fun _ => by ring]
    ring
  refine ⟨?_,h⟩
  rw [sum_add_distrib,example_1_2_1] at h
  rw [example_1_2_1]; linarith

abbrev ReversedPairing := p021_l29

theorem example_1_2_2 (a : ℕ → ℝ) (h : a 1 = 1)
    (r : ∀ n ≥ 1, a (n+1) = (1/((n : ℝ)+1))*a n) :
    ∀ n ≥ 1, a n = 1 / (n.factorial : ℝ) := by
  refine theorem_1_2_1 _ (by simp [h]) ?_
  intro n hn ih
  rw [r n hn, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_div_comm,one_mul]

abbrev ReciprocalFactorials := example_1_2_2

theorem example_1_2_3 (x : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (step : ∀ n, |x (n+2) - x (n+1)| ≤ r*|x (n+1)-x n|) (n : ℕ) :
    |x (n+1)-x n| ≤ r^n * |x 1-x 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih hr.le)

abbrev SuccessiveDifferenceControl := example_1_2_3

theorem example_1_2_4 (n : ℤ) :
    (2 ∣ 2*n-1 → 2 ∣ 2*(n+1)-1) ∧ ¬2 ∣ 2*n-1 := by omega

abbrev StepWithoutBase := example_1_2_4

theorem theorem_1_2_2 (P : ℤ → Prop) (a : ℤ) (first : P a)
    (step : ∀ n ≥ a, P n → P (n+1)) (n : ℤ) (hn : a ≤ n) : P n := by
  have h (k : ℕ) : P (a+k) := by
    induction k with
    | zero => simpa using first
    | succ k ih => simpa [add_assoc] using step (a+k) (by omega) ih
  have e : a + ((n-a).toNat : ℤ) = n := by omega
  simpa only [e] using h (n-a).toNat

abbrev IntegerInduction := theorem_1_2_2

theorem example_1_2_5 (n : ℤ) : 0 < 3*n+16 ↔ -5 ≤ n := by omega

abbrev LinearThreshold := example_1_2_5

theorem example_1_2_6 (n : ℕ) : 3^n < n.factorial ↔ 7 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    interval_cases n <;> norm_num [Nat.factorial] at h
  · intro hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ', Nat.factorial_succ]
      exact (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 3)).trans_le
        (Nat.mul_le_mul_right _ (by omega))

abbrev FactorialBeatsThree := example_1_2_6

theorem theorem_1_2_3 (P : ℤ → Prop) (a : ℤ) (first : P a)
    (step : ∀ n ≥ a, (∀ k, a ≤ k → k ≤ n → P k) → P (n+1))
    (n : ℤ) (hn : a ≤ n) : P n := by
  have h : ∀ m ≥ a, ∀ k, a ≤ k → k ≤ m → P k := by
    refine theorem_1_2_2 (fun m => ∀ k, a ≤ k → k ≤ m → P k) a ?_ ?_
    · intro k l u; rwa [le_antisymm u l]
    · intro m hm ih k l u
      by_cases e : k = m+1
      · rw [e]; exact step m hm ih
      · exact ih k l (by omega)
  exact h n hn n hn le_rfl

abbrev StrongIntegerInduction := theorem_1_2_3

theorem p024_l08 (p : ℕ) (hp : 2 ≤ p) :
    p.Prime ↔ ¬∃ r s : ℕ, 1 < r ∧ r < p ∧ 1 < s ∧ s < p ∧ r*s = p := by
  rw [Nat.prime_iff_not_exists_mul_eq, and_iff_right hp]
  apply not_congr
  constructor
  · rintro ⟨r,s,hr,hs,e⟩
    exact ⟨r,s,by nlinarith,hr,by nlinarith,hs,e⟩
  · rintro ⟨r,s,_,hr,_,hs,e⟩
    exact ⟨r,s,hr,hs,e⟩

abbrev PrimeByProperFactors := p024_l08

theorem p024_l09 :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
    ¬Nat.Prime 4 ∧ ¬Nat.Prime 6 ∧ ¬Nat.Prime 8 ∧ ¬Nat.Prime 9 ∧ ¬Nat.Prime 10 ∧
    (4 : ℕ) = 2*2 ∧ (6 : ℕ) = 2*3 ∧ (8 : ℕ) = 2*2*2 ∧ (9 : ℕ) = 3*3 ∧
    (10 : ℕ) = 2*5 ∧ (24 : ℕ) = 2*2*2*3 ∧ (25 : ℕ) = 5*5 := by decide

abbrev SmallFactorizations := p024_l09

theorem example_1_2_7 (n : ℕ) (hn : 2 ≤ n) :
    ∃ l : List ℕ, l.prod = n ∧ ∀ p ∈ l, Nat.Prime p :=
  ⟨n.primeFactorsList, Nat.prod_primeFactorsList (by omega),
    fun _ hp => Nat.prime_of_mem_primeFactorsList hp⟩

abbrev PrimeDecomposition := example_1_2_7

theorem exercise_1_2_1 (n : ℕ) : (∑ i ∈ range n, (2*i+1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

abbrev OddSum := exercise_1_2_1

theorem exercise_1_2_2 (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ)+1)^2) = (n : ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

abbrev SquareSum := exercise_1_2_2

theorem exercise_1_2_3 (n : ℕ) :
    (∑ i ∈ range n, (2*(i : ℝ)+1)^2) = (n : ℝ)*(4*(n : ℝ)^2-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

abbrev OddSquareSum := exercise_1_2_3

theorem exercise_1_2_4 (a : ℕ → ℝ) (n : ℕ) :
    |∑ i ∈ range n, a (i+1)| ≤ ∑ i ∈ range n, |a (i+1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (theorem_1_1_1 ..).trans (by linarith)

abbrev FiniteTriangle := exercise_1_2_4

theorem exercise_1_2_5 (a : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, 0 ≤ a (i+1)) :
    1 + (∑ i ∈ range n, a (i+1)) ≤ ∏ i ∈ range n, (1+a (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : ∀ i < n, 0 ≤ a (i+1) := fun i hi => h i (by omega)
    have hs := sum_nonneg (s := range n) (f := fun i => a (i+1))
      (fun i hi => h' i (mem_range.mp hi))
    rw [sum_range_succ,prod_range_succ]
    have ha := h n (by omega)
    nlinarith [ih h',mul_nonneg hs ha,
      mul_le_mul_of_nonneg_right (ih h') ha]

abbrev PositiveProductEstimate := exercise_1_2_5

theorem exercise_1_2_6 (a : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, a (i+1) ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∑ i ∈ range n, a (i+1)) ≤ ∏ i ∈ range n, (1-a (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : ∀ i < n, a (i+1) ∈ Set.Icc (0 : ℝ) 1 := fun i hi => h i (by omega)
    have hs := sum_nonneg (s := range n) (f := fun i => a (i+1))
      (fun i hi => (h' i (mem_range.mp hi)).1)
    rw [sum_range_succ,prod_range_succ]
    obtain ⟨ha,hb⟩ := h n (by omega)
    nlinarith [mul_nonneg hs ha, mul_le_mul_of_nonneg_right (ih h') (sub_nonneg.mpr hb)]

abbrev DeficitProductEstimate := exercise_1_2_6

theorem exercise_1_2_13_a (a : ℤ) (ha : 2 ≤ a) (n : ℕ) :
    ∃ q r : ℤ, (n : ℤ) = a*q+r ∧ 0 ≤ r ∧ r < a := by
  induction n with
  | zero => exact ⟨0,0,by simp,le_rfl,by omega⟩
  | succ n ih =>
    obtain ⟨q,r,e,l,u⟩ := ih
    by_cases h : r+1 = a
    · exact ⟨q+1,0,by push_cast; linarith,le_rfl,by omega⟩
    · exact ⟨q,r+1,by omega,by omega,by omega⟩

abbrev DivisionBySuccessor := exercise_1_2_13_a

theorem exercise_1_2_13_b (a : ℤ) (ha : 2 ≤ a) (n : ℤ) :
    ∃ q r : ℤ, n = a*q+r ∧ 0 ≤ r ∧ r < a :=
  ⟨n/a,n%a,by linarith [Int.emod_add_mul_ediv n a],
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

abbrev SignedDivision := exercise_1_2_13_b

theorem exercise_1_2_13_c (a n q r u v : ℤ) (ha : 2 ≤ a)
    (h : n = a*q+r ∧ 0 ≤ r ∧ r < a) (g : n = a*u+v ∧ 0 ≤ v ∧ v < a) :
    q = u ∧ r = v := by
  obtain ⟨e,l,t⟩ := h
  obtain ⟨f,m,s⟩ := g
  have eq : q = u := by
    rcases lt_trichotomy q u with h | h | h
    · nlinarith [mul_le_mul_of_nonneg_left (show q+1 ≤ u by omega) (by omega : 0 ≤ a)]
    · exact h
    · nlinarith [mul_le_mul_of_nonneg_left (show u+1 ≤ q by omega) (by omega : 0 ≤ a)]
  subst u
  exact ⟨rfl,by linarith⟩

abbrev UniqueQuotientRemainder := exercise_1_2_13_c

theorem p025_l76 (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : (p : ℤ) ∣ a*b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
  (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

abbrev IntegerPrimeDivisor := p025_l76

theorem exercise_1_2_14_a (p : ℕ) (hp : p.Prime) (l : List ℕ)
    (hl : ∀ q ∈ l, Nat.Prime q) (hd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons q l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (hl q (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun _ hx => hl _ (List.mem_cons_of_mem _ hx)) h))

abbrev PrimeOccursInProduct := exercise_1_2_14_a

theorem exercise_1_2_14_b (l m : List ℕ) (hl : ∀ q ∈ l, Nat.Prime q)
    (hm : ∀ q ∈ m, Nat.Prime q) (e : l.prod = m.prod) :
    l.length = m.length ∧ l.Perm m := by
  have h := (Nat.primeFactorsList_unique e hl).trans (Nat.primeFactorsList_unique rfl hm).symm
  exact ⟨h.length_eq,h⟩

abbrev PrimeListUniqueness := exercise_1_2_14_b

end

end Trench.IntroductionToRealAnalysis.Chapter01
