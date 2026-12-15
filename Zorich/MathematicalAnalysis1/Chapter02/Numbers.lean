import Zorich.MathematicalAnalysis1.Chapter02.Bounds
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set

-- 67:17-24 example AmbiguousContinuation | Two sequences agree on the initial three natural labels but disagree next.
theorem p067_l17 : ∃ f g : ℕ → ℕ, (∀ i < 3, f i = i+1 ∧ g i = i+1) ∧ f 3 ≠ g 3 :=
  ⟨fun i => i+1, fun i => if i < 3 then i+1 else 1, fun i h => ⟨rfl, if_pos h⟩, by decide⟩

-- 67:25-26 definition SuccessorClosedReals | Closed under translation by one.
def definition_2_2_1 (s : Set ℝ) := ∀ x ∈ s, x + 1 ∈ s

-- 67:27-27 example InductiveRays | The whole line and the positive ray.
theorem p067_l27 : definition_2_2_1 univ ∧ definition_2_2_1 (Ioi 0) :=
  ⟨fun _ _ => trivial, fun x h => (show 0 < x+1 from add_pos (show 0 < x from h) zero_lt_one)⟩

-- 67:28-59 claim InductiveIntersection | Intersections preserve the successor rule.
theorem p067_l28 (S : Set (Set ℝ)) (h : ∀ s ∈ S, definition_2_2_1 s) :
    definition_2_2_1 (⋂₀ S) :=
  fun x hx => mem_sInter.mpr fun s hs => h s hs x (mem_sInter.mp hx s hs)

-- 67:60-68:8 definition NaturalReals | Least inductive set starting at one.
def definition_2_2_2 : Set ℝ := ⋂₀ {s | (1 : ℝ) ∈ s ∧ definition_2_2_1 s}

-- 68:4-8 claim NaturalRepresentation | Identify the intersection with shifted casts; zero start gives all natural casts.
theorem p068_l04 (a : ℝ) :
    ⋂₀ {s | a ∈ s ∧ definition_2_2_1 s} = range (fun n : ℕ => (n : ℝ) + a) := by
  ext x
  constructor
  · intro h
    apply mem_sInter.mp h
    refine ⟨⟨0,by simp⟩, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,by push_cast; ring⟩
  · rintro ⟨n,rfl⟩
    refine mem_sInter.mpr fun s hs => ?_
    induction n with
    | zero => simpa using hs.1
    | succ n ih => simpa [Nat.cast_succ, add_right_comm] using hs.2 _ ih

local notation "N" => definition_2_2_2
lemma memN {x : ℝ} : x ∈ N ↔ ∃ n : ℕ, (n : ℝ)+1 = x := by
  rw [definition_2_2_2, p068_l04]; rfl

-- 68:9-19 theorem InductionFromOne | Induction follows from intersection minimality.
theorem induction_2_2 (E : Set ℝ) (h : E ⊆ N) (b : 1 ∈ E) (s : definition_2_2_1 E) :
    E = N := h.antisymm (fun _ hx => mem_sInter.mp hx E ⟨b,s⟩)

-- 68:22-33 claim NaturalOperations | 1°: closure of positive naturals under addition and multiplication.
theorem natural_2_2_1 {x y : ℝ} (hx : x ∈ N) (hy : y ∈ N) : x+y ∈ N ∧ x*y ∈ N := by
  obtain ⟨m,rfl⟩ := memN.mp hx
  obtain ⟨n,rfl⟩ := memN.mp hy
  exact ⟨memN.mpr ⟨m+n+1,by push_cast; ring⟩, memN.mpr ⟨m*n+m+n,by push_cast; ring⟩⟩

-- 68:34-41 claim PositiveNaturalPredecessor | 2°: predecessor except at one.
theorem natural_2_2_2 {x : ℝ} (hx : x ∈ N) (h : x ≠ 1) : x-1 ∈ N := by
  obtain ⟨n,rfl⟩ := memN.mp hx
  cases n with
  | zero => simp at h
  | succ n => exact memN.mpr ⟨n,by push_cast; ring⟩

-- 69:6-17 claim FirstNaturalGap | Every positive natural is one or at least two.
theorem p069_l06 {x : ℝ} (hx : x ∈ N) : x = 1 ∨ 2 ≤ x := by
  obtain ⟨n,rfl⟩ := memN.mp hx
  cases n with
  | zero => simp
  | succ n => right; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

-- 69:35-35 corollary NaturalSpacing | 4°: a strict increase costs at least one.
theorem natural_2_2_4 {x y : ℝ} (hx : x ∈ N) (hy : y ∈ N) (h : x < y) : x+1 ≤ y := by
  obtain ⟨m,rfl⟩ := memN.mp hx
  obtain ⟨n,rfl⟩ := memN.mp hy
  have e : m+1 < n+1 := by exact_mod_cast h
  exact_mod_cast Nat.succ_le_of_lt e

-- 68:42-69:32 claim FirstLargerNatural | 3°: the least larger natural is the successor.
theorem natural_2_2_3 {x : ℝ} (hx : x ∈ N) : IsLeast {y ∈ N | x < y} (x+1) := by
  refine ⟨⟨?_,by linarith⟩, fun _ hy => natural_2_2_4 hx hy.1 hy.2⟩
  obtain ⟨n,rfl⟩ := memN.mp hx
  exact memN.mpr ⟨n+1,by simp⟩

-- 69:36-37 corollary ImmediateSuccessor | 5°: no intervening natural.
theorem natural_2_2_5 {x : ℝ} (hx : x ∈ N) : ¬ ∃ y ∈ N, x < y ∧ y < x+1 := by
  rintro ⟨_,hy,h,k⟩
  exact k.not_ge (natural_2_2_4 hx hy h)

-- 69:38-40 corollary ImmediatePredecessor | 6°: adjacency below a noninitial natural.
theorem natural_2_2_6 {x : ℝ} (hx : x ∈ N) (h : x ≠ 1) :
    x-1 ∈ N ∧ ¬ ∃ y ∈ N, x-1 < y ∧ y < x :=
  ⟨natural_2_2_2 hx h, by simpa using natural_2_2_5 (natural_2_2_2 hx h)⟩

-- 69:42-70:10 claim NaturalMinimum | 7°: minimize the positive cast index.
theorem natural_2_2_7 {S : Set ℝ} (h : S ⊆ N) (hs : S.Nonempty) : ∃ a, IsLeast S a := by
  classical
  have e : ∃ n : ℕ, (n : ℝ)+1 ∈ S := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨n,rfl⟩ := memN.mp (h hx)
    exact ⟨n,hx⟩
  refine ⟨_, Nat.find_spec e, ?_⟩
  intro x hx
  obtain ⟨n,rfl⟩ := memN.mp (h hx)
  exact_mod_cast Nat.add_le_add_right (Nat.find_min' e hx) 1

-- 70:13-14 definition IntegralReals | Signed naturals with zero coincide with the embedded integers.
theorem definition_2_2_3 : range (Int.cast : ℤ → ℝ) = N ∪ (fun x => -x) '' N ∪ {0} := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ n => exact Or.inl (Or.inl (memN.mpr ⟨n,by simp⟩))
    | negSucc n => exact Or.inl (Or.inr ⟨n+1, memN.mpr ⟨n,rfl⟩, by simp⟩)
  · rintro ((hx | ⟨y,hy,rfl⟩) | hx)
    · obtain ⟨n,rfl⟩ := memN.mp hx
      exact ⟨n+1,by push_cast <;> rfl⟩
    · obtain ⟨n,rfl⟩ := memN.mp hy
      exact ⟨-(n+1 : ℤ),by push_cast <;> rfl⟩
    · exact ⟨0,by simpa using (show x = 0 from hx).symm⟩

-- 70:15-25 claim IntegerOperations | The additive group and compatibility of the signed embedding with sums and products.
theorem p070_l15 (m n : ℤ) : Nonempty (AddCommGroup ℤ) ∧
    ((m+n : ℤ) : ℝ) = m+n ∧ ((m*n : ℤ) : ℝ) = m*n :=
  ⟨⟨inferInstance⟩, Int.cast_add _ _, Int.cast_mul _ _⟩

-- 70:25-33 claim IntegerUnits | Only the two signed units have integral inverses; two witnesses failure of a group.
theorem p070_l25 (m : ℤ) : (IsUnit m ↔ m = 1 ∨ m = -1) ∧ ¬ IsUnit (2 : ℤ) :=
  ⟨Int.isUnit_iff, by norm_num [Int.isUnit_iff]⟩

-- 70:34-38 definition IntegerDivisibility | Divisibility via multiples, sign reduction and quotient criterion away from zero.
theorem p070_l34 (m n : ℤ) (hn : n ≠ 0) :
    (n ∣ m ↔ ∃ k, m = k*n) ∧ (n ∣ m ↔ n.natAbs ∣ m.natAbs) ∧
    (n ∣ m ↔ ∃ k : ℤ, (m : ℝ)/n = k) := by
  refine ⟨by simp [dvd_def,mul_comm], Int.natAbs_dvd_natAbs.symm, ?_⟩
  simp only [div_eq_iff (show (n : ℝ) ≠ 0 by exact_mod_cast hn), ← Int.cast_mul, Int.cast_inj]
  simp [dvd_def,mul_comm]

-- 70:41-41 definition PrimeDivisors | The two-divisor description for positive nonunits.
theorem p070_l41 (p : ℕ) (hp : 1 < p) : p.Prime ↔ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  rw [← not_iff_not, Nat.not_prime_iff_exists_dvd_ne hp]
  push Not
  simp [and_assoc]

-- 71:4-8 theorem PrimeFactorization | Prime list with prescribed product, unique up to permutation.
theorem fundamental_2_2 (n : ℕ) (hn : 0 < n) :
    ∃ l : List ℕ, l.prod = n ∧ (∀ p ∈ l, Nat.Prime p) ∧
      ∀ k : List ℕ, k.prod = n → (∀ p ∈ k, Nat.Prime p) → k.Perm l :=
  ⟨n.primeFactorsList, Nat.prod_primeFactorsList hn.ne',
    fun _ h => Nat.prime_of_mem_primeFactorsList h, fun _ => Nat.primeFactorsList_unique⟩

-- 71:9-10 definition RelativelyPrime | Shared divisors must be signed units.
def p071_l09 (m n : ℤ) := ∀ d : ℤ, d ∣ m → d ∣ n → d = 1 ∨ d = -1

-- 71:11-13 corollary PrimeProduct | The prime divisor alternative even without the coprimality restriction.
theorem p071_l11 (p : ℕ) (hp : p.Prime) (m n : ℤ) :
    (p : ℤ) ∣ m*n → (p : ℤ) ∣ m ∨ (p : ℤ) ∣ n :=
  (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd

-- 71:15-21 definition RationalReals | Rational image exactly the fractions with nonzero integer denominator.
theorem definition_2_2_4 (x : ℝ) :
    x ∈ range (Rat.cast : ℚ → ℝ) ↔ ∃ m n : ℤ, n ≠ 0 ∧ x = m/n := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.num,q.den,by exact_mod_cast q.den_ne_zero,by simp [Rat.cast_def]⟩
  · rintro ⟨m,n,_,rfl⟩
    exact ⟨(m : ℚ)/n,by push_cast <;> rfl⟩

-- 71:22-31 claim FractionExpansion | Common nonzero scaling leaves the quotient unchanged.
theorem p071_l22 (m n k : ℤ) (hn : n ≠ 0) (hk : k ≠ 0) :
    ((m*k : ℤ) : ℝ) / ((n*k : ℤ) : ℝ) = (m : ℝ)/n := by
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast hk)

-- 71:31-33 claim ReducedFraction | The standard numerator and positive denominator are reduced.
theorem p071_l31 (q : ℚ) :
    q = q.num / (q.den : ℚ) ∧ 0 < q.den ∧ q.num.natAbs.Coprime q.den :=
  ⟨(Rat.num_div_den q).symm, q.den_pos, q.reduced⟩

-- 71:34-47 claim ProportionalPairs | Cross multiplication is general; an integer multiplier exists with primitive first pair.
theorem p071_l45_corrected (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    ((a : ℚ)/b = (c : ℚ)/d ↔ a*d = c*b) ∧
    (IsCoprime a b → (a*d = c*b ↔ ∃ k : ℤ, c = k*a ∧ d = k*b)) := by
  refine ⟨by rw [div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hd)]; norm_cast, ?_⟩
  rintro ⟨u,v,h⟩
  constructor
  · intro e
    refine ⟨u*c+v*d,?_,?_⟩
    · linear_combination -c*h - v*e
    · linear_combination -d*h + u*e
  · rintro ⟨k,rfl,rfl⟩
    ring

-- 71:34-47 counterexample FractionExceptions | Zero numerator precludes the ratio of numerators; equal pairs scaled by two and three need not multiply integrally.
theorem p071_l45_obstruction :
    (0 : ℚ)/1 = 0/2 ∧ (2 : ℚ)/1 ≠ 0/0 ∧ (2 : ℚ)/2 = 3/3 ∧
    ¬ (∃ k : ℤ, 3 = k*2) ∧ ¬ ∃ k : ℤ, 2 = k*3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> rintro ⟨k, hk⟩ <;> omega

abbrev AmbiguousContinuation := @p067_l17
abbrev SuccessorClosedReals := @definition_2_2_1
abbrev InductiveRays := @p067_l27
abbrev InductiveIntersection := @p067_l28
abbrev NaturalReals := @definition_2_2_2
abbrev NaturalRepresentation := @p068_l04
abbrev InductionFromOne := @induction_2_2
abbrev NaturalOperations := @natural_2_2_1
abbrev PositiveNaturalPredecessor := @natural_2_2_2
abbrev FirstNaturalGap := @p069_l06
abbrev NaturalSpacing := @natural_2_2_4
abbrev FirstLargerNatural := @natural_2_2_3
abbrev ImmediateSuccessor := @natural_2_2_5
abbrev ImmediatePredecessor := @natural_2_2_6
abbrev NaturalMinimum := @natural_2_2_7
abbrev IntegralReals := @definition_2_2_3
abbrev IntegerOperations := @p070_l15
abbrev IntegerUnits := @p070_l25
abbrev IntegerDivisibility := @p070_l34
abbrev PrimeDivisors := @p070_l41
abbrev PrimeFactorization := @fundamental_2_2
abbrev RelativelyPrime := @p071_l09
abbrev PrimeProduct := @p071_l11
abbrev RationalReals := @definition_2_2_4
abbrev FractionExpansion := @p071_l22
abbrev ReducedFraction := @p071_l31
abbrev ProportionalPairs := @p071_l45_corrected
abbrev FractionExceptions := @p071_l45_obstruction

end
end Zorich.MathematicalAnalysis1.Chapter02
