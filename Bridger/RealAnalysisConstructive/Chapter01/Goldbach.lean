import Bridger.RealAnalysisConstructive.Chapter01.LimitArithmetic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.IntervalCases

namespace Bridger.RealAnalysisConstructive.Chapter01

open Finset Filter
open scoped Topology

def primePair (m : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = m
def goldbach := ∀ m : ℕ, 2 < m → Even m → primePair m
def pairTest (m : ℕ) := (List.range m).any fun a => decide (a.Prime ∧ (m-a).Prime)
theorem p084_l12 (m : ℕ) : pairTest m = true ↔ primePair m := by
  simp only [pairTest,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨a,t,p,q⟩; exact ⟨a,m-a,p,q,by omega⟩
  · rintro ⟨a,b,p,q,rfl⟩; exact ⟨a,by have := q.pos; omega,p,by simpa using q⟩
def alarm (m : ℕ) := (List.range m).any fun j =>
  decide (2 < j+1 ∧ Even (j+1)) && !(pairTest (j+1))
theorem p084_l15 (m : ℕ) : alarm m = true ↔ ∃ j ≤ m, 2 < j ∧ Even j ∧ ¬primePair j := by
  have neg (n : ℕ) : (!pairTest n) = true ↔ ¬primePair n := by
    rw [← p084_l12]; cases pairTest n <;> decide
  simp only [alarm,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    neg]
  constructor
  · rintro ⟨n,t,⟨u,v⟩,w⟩; exact ⟨n+1,by omega,u,v,w⟩
  · rintro ⟨_|j,t,u,v,w⟩
    · omega
    · exact ⟨j,by omega,⟨u,v⟩,w⟩
def residueSign (n : ℕ) := decide (n % 4 = 3)

variable (P : ℕ → Bool)
def goldDigit (n : ℕ) : ℚ := if n = 1 ∨ pairTest (2*n) = true then 0 else if P n then 1 else -1
lemma digitZero (n : ℕ) : goldDigit P n = 0 ↔ n = 1 ∨ primePair (2*n) := by
  unfold goldDigit; rw [← p084_l12]; split_ifs <;> simp_all
lemma digitBound (n : ℕ) : |goldDigit P n| ≤ 1 := by unfold goldDigit; split_ifs <;> norm_num
lemma primeDigit {p : ℕ} (h : p.Prime) : goldDigit P p = 0 :=
  (digitZero P _).mpr (.inr ⟨p,p,h,h,by omega⟩)
lemma digitsCharacterize : goldbach ↔ ∀ n : ℕ, 0 < n → goldDigit P n = 0 := by
  constructor
  · intro h n p; rw [digitZero]
    rcases eq_or_ne n 1 with t|t
    · exact .inl t
    · exact .inr (h _ (by omega) ⟨n,by omega⟩)
  · rintro h m u ⟨n,rfl⟩
    have t := ((digitZero P n).mp (h n (by omega))).resolve_left (by omega)
    rwa [two_mul] at t

def dyad (n : ℕ) := (1/2 : ℚ)^n
lemma dyadPos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity
lemma dyadStep (n : ℕ) : dyad (n+1) = dyad n/2 := by rw [dyad,dyad,pow_succ]; ring
def goldSum (n : ℕ) := ∑ i ∈ range n, goldDigit P (i+1) * dyad (i+1)
lemma stepGold (n : ℕ) : goldSum P (n+1) = goldSum P n + goldDigit P (n+1)*dyad (n+1) :=
  sum_range_succ _ _
lemma increment (n : ℕ) : |goldDigit P n * dyad n| ≤ dyad n := by
  rw [abs_mul,abs_of_pos (dyadPos n)]
  exact mul_le_of_le_one_left (dyadPos n).le (digitBound P n)
theorem p084_l45 {m n : ℕ} (h : m ≤ n) : |goldSum P n - goldSum P m| ≤ dyad m - dyad n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have k := abs_add_le (goldSum P n - goldSum P m) (goldDigit P (n+1)*dyad (n+1))
    rw [stepGold,add_sub_right_comm]
    linarith [increment P (n+1),dyadStep n]
theorem p084_l52 {m n : ℕ} (h : m ≤ n) :
    (∑ i ∈ Ico m n, dyad (i+1)) = dyad m - dyad n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [sum_Ico_succ_top h,ih,dyadStep]; ring

def goldBox (n : ℕ) : Q :=
  box (goldSum P (n+1)-dyad n) (goldSum P (n+1)+dyad n) (by linarith [dyadPos n])
def goldBoxes := Set.range (goldBox P)
lemma laterCenter {m n : ℕ} (h : m ≤ n) : goldSum P (n+1) ∈ goldBox P m := by
  have k := abs_le.mp (p084_l45 P (Nat.succ_le_succ h))
  simp only [NonemptyInterval.mem_def,goldBox,box]
  constructor <;> linarith [k.1,k.2,dyadPos (n+1),dyadStep m,dyadPos m]
theorem p085_l15 (n : ℕ) {e : ℚ} (p : 0 < e) (a : 2/e < (n:ℚ)+1) : width (goldBox P n) < e := by
  have h : ((n:ℚ)+1)*dyad n ≤ 1 := by
    clear a
    induction n with
    | zero => norm_num [dyad]
    | succ n ih =>
      rw [dyadStep,Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (dyadPos n).le]
  have b := (div_lt_iff₀ p).mp a
  refine lt_of_mul_lt_mul_left ?_ (show (0:ℚ) ≤ (n:ℚ)+1 by positivity)
  simp only [width,goldBox,box]; nlinarith
theorem exercise_goldbach_1 : good (goldBoxes P) := by
  constructor
  · intro e p; obtain ⟨n,_,k⟩ := bigNat (2/e)
    exact ⟨_,⟨n,rfl⟩,p085_l15 P n p (by linarith)⟩
  · rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    exact ⟨goldSum P (max m n+1),laterCenter P (le_max_left _ _),laterCenter P (le_max_right _ _)⟩
def goldR : Number := ⟨goldBoxes P,exercise_goldbach_1 P⟩
theorem exercise_1_6_4 {e : ℚ} (p : 0 < e) :
    goldR P < 0 ∨ 0 < goldR P ∨ absR (goldR P) < embed e := by
  have t := proposition_1_6_9 (goldR P) 0 p
  simpa [realLt] using t
theorem p085_l08 : 0 ≤ goldR (fun _ => true) := by
  apply weak_iff.mpr; rintro I i _ ⟨n,rfl⟩
  have u : I = pt 0 := i; subst I
  change 0 ≤ goldSum (fun _ => true) (n+1) + dyad n
  refine add_nonneg ?_ (dyadPos n).le
  exact sum_nonneg fun i _ => mul_nonneg (by unfold goldDigit; split <;> norm_num) (dyadPos _).le
lemma zeroSum {n : ℕ} (h : ∀ i, 0 < i → i ≤ n → goldDigit P i = 0) : goldSum P n = 0 := by
  apply sum_eq_zero
  intro i p; rw [h (i+1) (by omega) (mem_range.mp p),zero_mul]
theorem p085_l20 : absR (goldR P) ≤ embed (1/256) := by
  have a : goldSum P 9 = 0 := by
    apply zeroSum; intro i p q; rw [digitZero,← p084_l12]; interval_cases i <;> decide
  have t := inside (A := goldR P) (I := goldBox P 8) ⟨8,rfl⟩
  norm_num [brackets,goldBox,box,a,dyad] at t
  rw [realLe,valAbs,abs_le]; norm_num; exact t

/- A later doubled prime contributes zero. It keeps the rest of the binary
   expansion strictly below a first nonzero digit, even for arbitrary signs. -/
lemma firstDigit {n : ℕ} (s : goldSum P n = 0) (d : goldDigit P (n+1) ≠ 0) :
    (goldDigit P (n+1) = 1 ∧ 0 < goldR P) ∨ (goldDigit P (n+1) = -1 ∧ goldR P < 0) := by
  obtain ⟨p,t,h⟩ := Nat.exists_infinite_primes (n+2)
  have z : p-1+1 = p := by omega
  have u := abs_le.mp (p084_l45 P (show n+1 ≤ p-1 by omega))
  have w := abs_le.mp (increment P (p+1))
  have r : dyad (p-1) = 2*dyad p := by have k := dyadStep (p-1); rw [z] at k; linarith
  have l : goldSum P p = goldSum P (p-1) := by
    have k := stepGold P (p-1); rw [z,primeDigit P h,zero_mul,add_zero] at k; exact k
  have k : goldDigit P (n+1) = 1 ∨ goldDigit P (n+1) = -1 := by
    unfold goldDigit at d ⊢; split_ifs at * <;> simp_all
  rw [stepGold P n,s,zero_add] at u
  have a : goldBox P p ∈ (goldR P).boxes := ⟨p,rfl⟩
  rcases k with b|b
  · refine .inl ⟨b,fromLeft a ?_⟩
    rw [b,one_mul] at u
    simp only [goldBox,box,stepGold P p,l]; linarith [dyadPos p,dyadStep p,u.1,w.1]
  · refine .inr ⟨b,fromRight a ?_⟩
    rw [b,neg_one_mul] at u
    simp only [goldBox,box,stepGold P p,l]; linarith [dyadPos p,dyadStep p,u.2,w.2]
theorem exercise_goldbach_2 : goldbach ↔ goldR P ≈ 0 := by
  rw [digitsCharacterize P]; constructor
  · intro h; apply sameRational.mpr
    rintro _ ⟨n,rfl⟩
    have k : goldSum P (n+1) = 0 := zeroSum P (fun i p _ => h i p)
    simp only [NonemptyInterval.mem_def,goldBox,box,k]; constructor <;> linarith [dyadPos n]
  · intro a
    have k (n : ℕ) : goldSum P n = 0 ∧ (0 < n → goldDigit P n = 0) := by
      induction n with
      | zero => simp [goldSum]
      | succ n ih =>
        have d : goldDigit P (n+1) = 0 := by
          by_contra b
          rcases firstDigit P ih.1 b with ⟨_,q⟩|⟨_,q⟩
          · exact ((p057_l05 _ _).mp a).1 q
          · exact ((p057_l05 _ _).mp a).2 q
        exact ⟨by rw [stepGold,ih.1,d]; ring,fun _ => d⟩
    exact fun n => (k n).2
theorem p085_l18 (k : goldR P ≈ 0 ∨ goldR P < 0 ∨ 0 < goldR P) :
    goldbach ∨ ∃ m, alarm m = true := by
  rcases k with h|h
  · exact .inl ((exercise_goldbach_2 P).mpr h)
  have t := (p057_l33 _).mp (show apart (goldR P) from h)
  obtain ⟨_,⟨n,rfl⟩,d⟩ := t
  right; refine ⟨2*(n+1),?_⟩
  cases a : alarm (2*(n+1)) with
  | true => rfl
  | false =>
    have z : goldSum P (n+1) = 0 := by
      apply zeroSum; intro i u v
      rw [digitZero]; rcases eq_or_ne i 1 with e|e
      · exact .inl e
      right; rw [← p084_l12]
      cases b : pairTest (2*i) with
      | true => rfl
      | false =>
        have x := (p084_l15 (2*(n+1))).mpr ⟨2*i,by omega,by omega,⟨i,by omega⟩,by rw [← p084_l12,b]; decide⟩
        simp [a] at x
    simp only [away,goldBox,box,z] at d; rcases d with d|d <;> linarith [dyadPos n]
theorem p085_l33 : (goldR P-absR (goldR P))*(goldR P+absR (goldR P)) ≈ 0 := by
  simp only [realEq,valMul,valAdd,valSub,valAbs,valZero]; rw [mul_comm,← sq_sub_sq,sq_abs,sub_self]
theorem p085_l33_precision (n : ℕ) {e : ℚ} (p : 0 < e) (a : 2/e < (n:ℚ)+1) :
    mag (goldBox P n) ∈ (absR (goldR P)).boxes ∧ width (mag (goldBox P n)) < e :=
  ⟨⟨_,⟨n,rfl⟩,rfl⟩,(proposition_1_1_30 _).trans_lt (p085_l15 P n p a)⟩
theorem exercise_goldbach_3 (A : Number) :
    (A-absR A)*(A+absR A) ≈ A*A-absR A*absR A ∧ A*A-absR A*absR A ≈ 0 ∧
    (A-absR A ≈ 0 ↔ 0 ≤ A) ∧ (A+absR A ≈ 0 ↔ A ≤ 0) ∧
    (1:Number)-absR 1 ≈ 0 ∧ ¬(1:Number)+absR 1 ≈ 0 := by
  simp only [realEq,realLe,valMul,valAdd,valSub,valAbs,valZero,valOne]
  refine ⟨by ring,by rw [← sq,← sq,sq_abs,sub_self],?_,?_,by norm_num,by norm_num⟩ <;>
    simp only [abs_eq_max_neg] <;> grind

theorem p085_l04 :
    HasSum (fun i : ℕ => ((goldDigit P (i+1)*dyad (i+1) : ℚ) : ℝ)) (val (goldR P)) := by
  have h : Summable (fun i : ℕ => ‖((goldDigit P (i+1)*dyad (i+1) : ℚ) : ℝ)‖) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro i; rw [norm_norm,Real.norm_eq_abs]
    have u : |goldDigit P (i+1)*dyad (i+1)| ≤ dyad i :=
      (increment P _).trans (by rw [dyadStep]; linarith [dyadPos i])
    rw [← Rat.cast_abs]
    exact (Rat.cast_le.mpr u).trans_eq (by norm_num [dyad])
  rw [hasSum_iff_tendsto_nat_of_summable_norm h,← tendsto_add_atTop_iff_nat 1,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro n
  have u := inside (A := goldR P) (I := goldBox P n) ⟨n,rfl⟩
  simp only [brackets,goldBox,box,Rat.cast_add,Rat.cast_sub] at u
  have t : (dyad n : ℝ) = (1/2:ℝ)^n := by simp [dyad]
  rw [Real.dist_eq,abs_le,← Rat.cast_sum,← t]
  change -(dyad n : ℝ) ≤ (goldSum P (n+1):ℝ) - val (goldR P) ∧ (goldSum P (n+1):ℝ) - val (goldR P) ≤ dyad n
  constructor <;> linarith [u.1,u.2]

abbrev GoldbachConjecture := @goldbach
abbrev CheckPairs := @pairTest
abbrev CheckPairsCorrect := @p084_l12
abbrev FiniteRefutation := @p084_l15
abbrev ThirdResidue := @residueSign
abbrev SignedDigit := @goldDigit
abbrev GoldbachPrefix := @goldSum
abbrev DyadicTail := @p084_l45
abbrev DyadicTelescope := @p084_l52
abbrev GoldbachFamily := @goldBoxes
abbrev GoldbachPrecision := @p085_l15
abbrev GoldbachValidity := @exercise_goldbach_1
abbrev GoldbachNumber := @goldR
abbrev GoldbachApproximation := @exercise_1_6_4
abbrev UnsignedGoldbach := @p085_l08
abbrev SmallGoldbach := @p085_l20
abbrev GoldbachEquivalence := @exercise_goldbach_2
abbrev ExactGoldbachDecision := @p085_l18
abbrev GoldbachFactors := @p085_l33
abbrev FactorSelection := @exercise_goldbach_3
abbrev GoldbachSeries := @p085_l04

abbrev GoldbachMagnitudePrecision := @p085_l33_precision

end Bridger.RealAnalysisConstructive.Chapter01
