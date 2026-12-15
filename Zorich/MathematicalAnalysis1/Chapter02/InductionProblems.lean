import Zorich.MathematicalAnalysis1.Chapter02.Positional
import Zorich.MathematicalAnalysis1.Chapter01.Cardinals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.WLOG
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set

inductive Brackets (op : ℝ → ℝ → ℝ) : List ℝ → ℝ → Prop
  | leaf (x) : Brackets op [x] x
  | pair {s t x y} : Brackets op s x → Brackets op t y → Brackets op (s++t) (op x y)

-- 87:9-11 exercise BracketedAddition | Every binary bracketing evaluates to the list sum.
theorem exercise_2_2_1_a {s : List ℝ} {x : ℝ} (h : Brackets (· + ·) s x) : x = s.sum := by
  induction h with
  | leaf => simp
  | pair _ _ a b => simp [a,b]

-- 87:12-12 exercise BracketedProduct | Induction over the multiplication tree.
theorem exercise_2_2_1_b {s : List ℝ} {x : ℝ} (h : Brackets (· * ·) s x) : x = s.prod := by
  induction h with
  | leaf => simp
  | pair _ _ a b => simp [a,b]

-- 87:13-13 exercise InductiveTriangle | Sum of magnitudes dominates the magnitude by induction.
theorem exercise_2_2_1_c (s : List ℝ) : |s.sum| ≤ (s.map abs).sum := by
  induction s with
  | nil => simp
  | cons x s ih => simpa using (abs_add_le x s.sum).trans (add_le_add le_rfl ih)

-- 87:14-14 exercise InductiveModulus | Modulus distributes through products.
theorem exercise_2_2_1_d (s : List ℝ) : |s.prod| = (s.map abs).prod := by
  induction s <;> simp_all [abs_mul]

-- 87:15-15 exercise PositiveDifference | Subtracting the smaller positive natural stays positive.
theorem exercise_2_2_1_e (m n : ℕ) (h : m < n) : 0 < n-m := by
  induction m generalizing n with
  | zero => simpa using h
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => simpa using ih n (Nat.lt_of_succ_lt_succ h)

-- 87:16-17 exercise BernoulliEquality | Bernoulli including all equality cases for positive exponents.
theorem exercise_2_2_1_f (x : ℝ) (h : -1 < x) (n : ℕ) (hn : 0 < n) :
    1+n*x ≤ (1+x)^n ∧ (1+n*x = (1+x)^n ↔ n = 1 ∨ x = 0) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    by_cases e : x = 0
    · simp [e]
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    have k := mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ 1+x by linarith)
    have l : 1+(↑(n+1) : ℝ)*x < (1+x)^(n+1) := by
      rw [pow_succ]; push_cast
      nlinarith [mul_pos p (sq_pos_of_ne_zero e)]
    exact ⟨l.le,iff_of_false l.ne (by simp [e]; omega)⟩

-- 87:18-23 exercise NewtonExpansion | The Pascal-induction binomial theorem and descending-factorial coefficients.
theorem exercise_2_2_1_g (a b : ℝ) (n : ℕ) :
    (a+b)^n = ∑ i ∈ Finset.range (n+1), b^i*a^(n-i)*(n.choose i : ℝ) ∧
    ∀ i, n.choose i = n.descFactorial i / i.factorial :=
  ⟨by rw [add_comm a,add_pow],fun i => Nat.choose_eq_descFactorial_div_factorial n i⟩

-- 87:24-24 exercise IntegerRationalInduction | Both embedded rings are closed under successor.
theorem exercise_2_2_2_a : definition_2_2_1 (range (Int.cast : ℤ → ℝ)) ∧
    definition_2_2_1 (range (Rat.cast : ℚ → ℝ)) := by
  constructor <;> rintro _ ⟨x,rfl⟩ <;> exact ⟨x+1,by simp⟩

-- 87:25-25 exercise OtherInductiveSets | Positive rays starting below one contain a fraction but not zero or one half of the threshold.
theorem exercise_2_2_2_b (c : ℝ) (hc : 0 ≤ c) (l : c < 1/2) :
    definition_2_2_1 (Ioi c) ∧ Ioi c ≠ definition_2_2_2 ∧
    Ioi c ≠ range (Int.cast : ℤ → ℝ) ∧ Ioi c ≠ range (Rat.cast : ℚ → ℝ) ∧ Ioi c ≠ univ := by
  have z : (0 : ℝ) ∉ Ioi c := not_lt.mpr hc
  refine ⟨fun x h => lt_trans (show c < x from h) (by linarith),fun h => ?_,fun h => z ?_,fun h => z ?_,fun h => z ?_⟩
  · obtain ⟨n,e⟩ := memN.mp (h ▸ (show (1/2 : ℝ) ∈ Ioi c from l))
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [h]; exact ⟨0,by simp⟩
  · rw [h]; exact ⟨0,by simp⟩
  · rw [h]; trivial

-- 87:26-28 counterexample EmptyInductive | Empty is inductive, bounded, and finite.
theorem exercise_2_2_3_obstruction :
    definition_2_2_1 ∅ ∧ BddAbove (∅ : Set ℝ) ∧ (∅ : Set ℝ).Finite :=
  ⟨by simp [definition_2_2_1],⟨0,by simp⟩,finite_empty⟩

-- 87:26-26 exercise InductiveUnbounded | A member and all its positive translates rule out an upper bound.
theorem exercise_2_2_3_corrected {S : Set ℝ} (h : definition_2_2_1 S) (k : S.Nonempty) :
    ¬ BddAbove S := by
  obtain ⟨x,hx⟩ := k
  rintro ⟨b,hb⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (b-x)
  have e : x+n ∈ S := by
    clear hn
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [add_assoc] using h _ ih
  linarith [hb e]

-- 87:27-28 exercise InductiveInfinite | Dedekind infinitude for inhabited inductive sets.
theorem exercise_2_2_4_a_corrected {S : Set ℝ} (h : definition_2_2_1 S) (k : S.Nonempty) :
    ∃ A : Set S, A ⊂ univ ∧ Nonempty (S ≃ A) := by
  apply (Chapter01.p047_l29 S).mp
  exact Set.infinite_coe_iff.mpr (fun e => exercise_2_2_3_corrected h k e.bddAbove)

-- 87:29-29 exercise InitialCardinal | The first n positive indices have cardinality n.
theorem exercise_2_2_4_b (n : ℕ) : (Finset.Icc 1 n).card = n := by simp

inductive Euclid : ℕ → ℕ → ℕ → Prop
  | stop (a) : Euclid a 0 a
  | step {a b d r} (q : ℕ) : a = q*b+r → r < b → Euclid b r d → Euclid a b d

-- 87:30-41 exercise EuclideanDescent | A finite chain of divisions ending at the gcd, also when the first remainder is zero.
theorem exercise_2_2_5_a (m n : ℕ) : Euclid m n (m.gcd n) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases e : n = 0
    · subst n; simpa using Euclid.stop m
    have p := Nat.mod_lt m (Nat.pos_of_ne_zero e)
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    exact Euclid.step (m/n) (by rw [mul_comm,Nat.div_add_mod]) p (ih _ p n)

-- 88:4-5 exercise BezoutCoefficients | Integer coefficients for the gcd and the coprime specialization.
theorem exercise_2_2_5_b (m n : ℕ) : ∃ p q : ℤ, p*m+q*n = m.gcd n ∧
    (m.Coprime n → p*m+q*n = 1) := by
  refine ⟨Nat.gcdA m n,Nat.gcdB m n,?_⟩
  rw [mul_comm (Nat.gcdA _ _),mul_comm (Nat.gcdB _ _),← Nat.gcd_eq_gcd_ab]
  exact ⟨rfl,fun h => by simp [h.gcd_eq_one]⟩

-- 88:6-7 exercise FactorizationInduction | Construct factors by descent on a prime divisor; compare the resulting lists by permutation.
theorem exercise_2_2_6 (n : ℕ) (hn : 0 < n) :
    ∃ l : List ℕ, l.prod = n ∧ (∀ p ∈ l, Nat.Prime p) ∧
      ∀ k : List ℕ, k.prod = n → (∀ p ∈ k, Nat.Prime p) → k.Perm l := by
  suffices ∃ l : List ℕ, l.prod = n ∧ ∀ p ∈ l, Nat.Prime p by
    obtain ⟨l,h,k⟩ := this
    exact ⟨l,h,k,fun _ a b => (Nat.primeFactorsList_unique a b).trans
      (Nat.primeFactorsList_unique h k).symm⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 1
    · exact ⟨[],by simp [e]⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨l,h,k⟩ := ih (n/p) (Nat.div_lt_self hn hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn d) hp.pos)
    exact ⟨p::l,by simp [h,Nat.mul_div_cancel' d],by simpa [hp] using k⟩

-- 88:8-9 exercise PrimeAlternative | A prime dividing a product divides a factor.
theorem exercise_2_2_7 {p m n : ℕ} (h : p.Prime) : p ∣ m*n → p ∣ m ∨ p ∣ n := h.dvd_mul.mp

-- 88:10-11 exercise InfinitePrimes | Infinitely many prime naturals.
theorem exercise_2_2_8 : {p : ℕ | Nat.Prime p}.Infinite := Nat.infinite_setOf_prime

-- 88:12-13 exercise IrrationalRoot | Non-perfect positive powers have no rational root, including negative candidates.
theorem exercise_2_2_9 (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : ¬∃ k : ℕ, 0 < k ∧ k^m = n) (x : ℝ) (hx : x^m = n) : Irrational x := by
  refine irrational_nrt_of_notint_nrt m n (by simpa using hx) ?_ hm
  rintro ⟨z,rfl⟩
  have e : z^m = (n : ℤ) := by exact_mod_cast hx
  have k : z.natAbs^m = n := by simpa using congrArg Int.natAbs e
  exact h ⟨_,Nat.pos_of_ne_zero fun a => by simp [a,zero_pow hm.ne'] at k; omega,k⟩

-- 88:14-16 exercise PeriodicDigits | Repeated residues modulo denominator times radix give equal digits forever after.
theorem exercise_2_2_10 (q m n : ℕ) [NeZero q] (hn : 0 < n) :
    ∃ i t : ℕ, 0 < t ∧ ∀ j, Real.digits ((m : ℝ)/n) q (i+j+t) =
      Real.digits ((m : ℝ)/n) q (i+j) := by
  have hq := NeZero.pos q
  let r : ℕ → Fin (n*q) := fun i => ⟨m*q^(i+1) % (n*q),Nat.mod_lt _ (by positivity)⟩
  obtain ⟨i,k,h,ne⟩ := Function.not_injective_iff.mp (not_injective_infinite_finite r)
  wlog l : i < k generalizing i k
  · exact this k i h.symm ne.symm (by omega)
  refine ⟨i,k-i,by omega,fun j => ?_⟩
  rw [show i+j+(k-i) = k+j by omega]
  have e : m*q^(i+j+1) ≡ m*q^(k+j+1) [MOD n*q] := by
    have a : m*q^(i+1) ≡ m*q^(k+1) [MOD n*q] := congrArg Fin.val h
    simpa [show i+j+1 = i+1+j by omega,show k+j+1 = k+1+j by omega,
      pow_add,mul_assoc] using a.mul_right (q^j)
  apply Fin.ext
  simp only [Real.digits,Fin.val_ofNat,div_mul_eq_mul_div,← Nat.cast_pow,← Nat.cast_mul,
    Nat.floor_div_eq_div]
  have u : m*q^(k+j+1) % (n*q) = m*q^(i+j+1) % (n*q) := e.symm
  simpa only [Nat.mod_mul_right_div_self] using congrArg (· / n) u

-- 88:14-16 claim SignedPeriodicDigits | After removing sign and shifting by the order, the mantissa of any rational is still rational, including a zero input.
theorem p088_l14 (x : ℚ) (q : ℕ) [NeZero q] (p : ℤ) :
    ∃ i t : ℕ, 0 < t ∧ ∀ j, Real.digits (|(x : ℝ)|/(q : ℝ)^(p+1)) q (i+j+t) =
      Real.digits (|(x : ℝ)|/(q : ℝ)^(p+1)) q (i+j) := by
  have hq := NeZero.pos q
  let r : ℚ := x/(q : ℚ)^(p+1)
  have e : |(x : ℝ)|/(q : ℝ)^(p+1) = (r.num.natAbs : ℝ)/r.den := by
    have h : (r : ℝ) = (r.num : ℝ)/r.den := Rat.cast_def r
    have k : (r : ℝ) = (x : ℝ)/(q : ℝ)^(p+1) := by simp [r]
    rw [← abs_of_pos (by positivity : 0 < (q : ℝ)^(p+1)),← abs_div,← k,h,abs_div]
    simp
  rw [e]
  exact exercise_2_2_10 _ _ _ r.den_pos

-- 88:17-23 definition WellApproximated | Both positive integer parameters and positive denominator; exclude rational inputs.
def p088_l17 (x : ℝ) := Irrational x ∧ ∀ n N : ℕ, 0 < n → 0 < N →
  ∃ a b : ℤ, 0 < b ∧ |x-a/b| < 1/((N : ℝ)*(b : ℝ)^n)

-- 88:24-24 exercise LiouvilleExample | The decimal factorial series gives arbitrarily good approximations.
theorem exercise_2_2_11_a : p088_l17 (liouvilleNumber 10) := by
  have h := liouville_liouvilleNumber (show 2 ≤ 10 by decide)
  refine ⟨h.irrational,fun n N hn hN => ?_⟩
  obtain ⟨a,b,hb,_,e⟩ := h (N+n)
  have t : (2 : ℝ) ≤ b := by exact_mod_cast (show (2 : ℤ) ≤ b by omega)
  have p : (0 : ℝ) < b := by linarith
  have k : (N : ℝ) ≤ (b : ℝ)^N :=
    le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)
      (pow_le_pow_left₀ (by norm_num) t N)
  rw [pow_add] at e
  exact ⟨a,b,by omega,e.trans_le (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right k (by positivity)))⟩

-- 88:25-26 exercise LiouvilleTheorem | Double the denominator to obtain Mathlib's strict denominator condition.
theorem exercise_2_2_11_b {x : ℝ} (h : p088_l17 x) : Transcendental ℚ x := by
  suffices Liouville x from fun e => this.transcendental ((p073_l04 x).1.mpr e)
  intro n
  obtain ⟨a,b,hb,e⟩ := h.2 (n+1) (2^(n+1)) (by omega) (by positivity)
  refine ⟨2*a,2*b,by omega,h.1.ne_rational _ _,?_⟩
  have p : (1 : ℝ) ≤ 2*b := by exact_mod_cast (show (1 : ℤ) ≤ 2*b by omega)
  push_cast at *
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← mul_pow,pow_succ] at e
  exact e.trans_le (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) p))

abbrev BracketedAddition := @exercise_2_2_1_a
abbrev BracketedProduct := @exercise_2_2_1_b
abbrev InductiveTriangle := @exercise_2_2_1_c
abbrev InductiveModulus := @exercise_2_2_1_d
abbrev PositiveDifference := @exercise_2_2_1_e
abbrev BernoulliEquality := @exercise_2_2_1_f
abbrev NewtonExpansion := @exercise_2_2_1_g
abbrev IntegerRationalInduction := @exercise_2_2_2_a
abbrev OtherInductiveSets := @exercise_2_2_2_b
abbrev EmptyInductive := @exercise_2_2_3_obstruction
abbrev InductiveUnbounded := @exercise_2_2_3_corrected
abbrev InductiveInfinite := @exercise_2_2_4_a_corrected
abbrev InitialCardinal := @exercise_2_2_4_b
abbrev EuclideanDescent := @exercise_2_2_5_a
abbrev BezoutCoefficients := @exercise_2_2_5_b
abbrev FactorizationInduction := @exercise_2_2_6
abbrev PrimeAlternative := @exercise_2_2_7
abbrev InfinitePrimes := @exercise_2_2_8
abbrev IrrationalRoot := @exercise_2_2_9
abbrev PeriodicDigits := @exercise_2_2_10
abbrev SignedPeriodicDigits := @p088_l14
abbrev WellApproximated := @p088_l17
abbrev LiouvilleExample := @exercise_2_2_11_a
abbrev LiouvilleTheorem := @exercise_2_2_11_b

end
end Zorich.MathematicalAnalysis1.Chapter02
