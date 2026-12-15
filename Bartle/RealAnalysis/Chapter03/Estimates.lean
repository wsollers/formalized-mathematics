import Bartle.RealAnalysis.Chapter03.Euler
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Set Topology
variable {x : SeqR} {a b : ℝ}

-- 69:38-40 TailCutoffFails
theorem p069_l40_counterexample : ¬ 1 ≤ (1:ℕ)-2 := by decide
-- 69:38-40 PositiveTailCutoff
theorem p069_l40_corrected (k m : ℕ) (h : ∀ n ≥ k, |x n-a| < b) :
    1 ≤ max 1 (k-m) ∧ ∀ n ≥ max 1 (k-m), |definition_3_1_8 x m n-a| < b :=
  ⟨le_max_left _ _,fun n hn => h _ (by omega)⟩
-- 70:57-60 AlternativeCutoff
theorem p070_l59 (n : ℕ) (hn : 25 ≤ n) : (0.8:ℝ)^n < 0.01 := p068_l84.2 n (by omega)
-- 70:62-71:26 RootErrorByBernoulli
theorem p070_l62 (p : 1 ≤ a) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ a^(1/(n:ℝ))-1 ∧ a^(1/(n:ℝ))-1 ≤ (a-1)/n := by
  have t : 1 ≤ a^(1/(n:ℝ)) := Real.one_le_rpow p (by positivity)
  have h := one_add_mul_le_pow (show -2 ≤ a^(1/(n:ℝ))-1 by linarith) n
  have s : (1+(a^(1/(n:ℝ))-1))^n = a := by
    rw [show 1+(a^(1/(n:ℝ))-1) = a^(1/(n:ℝ)) by ring,one_div,
      Real.rpow_inv_natCast_pow (by linarith) (by omega)]
  rw [s] at h
  exact ⟨sub_nonneg.mpr t,(le_div_iff₀ (by positivity)).mpr (by nlinarith)⟩
-- 71:28-44 SelfRootError
theorem p071_l39 (n : ℕ) (hn : 1 < n) :
    0 ≤ selfRoot n-1 ∧ selfRoot n-1 ≤ Real.sqrt (2/((n:ℝ)-1)) := by
  have p : (1:ℝ) < n := by exact_mod_cast hn
  have t : 0 ≤ selfRoot n-1 := sub_nonneg.mpr (Real.one_le_rpow p.le (by positivity))
  have h := p071_l29 t n
  have s : (1+(selfRoot n-1))^n = (n:ℝ) := by
    rw [show 1+(selfRoot n-1) = selfRoot n by ring,selfRoot,one_div,
      Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  rw [s] at h
  have q := sub_pos.mpr p
  refine ⟨t,Real.le_sqrt_of_sq_le ((le_div_iff₀ q).mpr ?_)⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) t]
-- 374:83-84 FourReciprocalMajorants
theorem hint_3_1_6 (n : ℕ) (hn : 1 ≤ n) :
    1/Real.sqrt ((n:ℝ)+7) < 1/Real.sqrt n ∧
    |2*(n:ℝ)/(n+2)-2| = 4/(n+2) ∧ 4/((n:ℝ)+2) < 4/n ∧
    Real.sqrt n/((n:ℝ)+1) < 1/Real.sqrt n ∧ |(-1:ℝ)^n*(n:ℝ)/(n^2+1)| ≤ 1/(n:ℝ) := by
  refine ⟨one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt (by positivity) (by linarith)),
    ?_,by field_simp; linarith,?_,?_⟩
  · rw [show 2*(n:ℝ)/(n+2)-2 = -(4/(n+2)) by field_simp; ring,abs_neg,abs_of_pos (by positivity)]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity),Real.mul_self_sqrt (by positivity)]
    linarith
  · simpa [abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^2+1)] using
      (hint_3_1_5_a n (by positivity)).2.le
-- 375:10-10 SummandIdentity
theorem hint_3_2_3 (x y : SeqR) : y = (x+y)-x := by simp
-- 375:20-20 MaximumFormula
theorem hint_3_2_22 (x y : ℝ) : max x y = (x+y+|x-y|)/2 := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
-- 76:48-77:36 DivergentConstituents
theorem p076_l49 :
    p066_l32 (fun n => 2*(n:ℝ)+1) ∧ p066_l32 (fun n => (n:ℝ)+5) ∧
    p066_l32 (fun n => 2*(n:ℝ)) ∧ p066_l32 (fun n => (n:ℝ)^2+1) := by
  refine ⟨escapes (tendsto_atTop_mono (fun n => ?_) example_3_6_2_a),
    escapes (tendsto_atTop_mono (fun n => ?_) example_3_6_2_a),
    escapes (tendsto_atTop_mono (fun n => ?_) example_3_6_2_a),
    escapes (tendsto_atTop_mono (fun n => ?_) example_3_6_2_b)⟩ <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
-- 78:9-14 ZeroRootObstruction
theorem p078_l10_counterexample : (0:ℝ) ≤ 0 ∧ ¬ 0 < Real.sqrt 0 := by simp
-- 78:9-14 NonnegativePrincipalRoot
theorem p078_l10_corrected (p : 0 ≤ a) : 0 ≤ Real.sqrt a ∧ (Real.sqrt a)^2 = a :=
  ⟨Real.sqrt_nonneg _,Real.sq_sqrt p⟩
-- 79:70-71 ProductRuleMissingHypothesis
theorem exercise_3_2_7_example :
    ∃ u v : SeqR, Lim u 0 ∧ definition_3_2_1 v ∧ p066_l32 v ∧ Lim (u*v) 0 :=
  ⟨_,_,example_3_1_6_a,example_3_2_8_b.1,example_3_2_8_b.2,
    exercise_3_2_7 example_3_1_6_a example_3_2_8_b.1⟩
-- 91:18-25 BisectionPartitionObstruction
theorem p091_l18_counterexample :
    let x : SeqR := fun n => if n%2 = 0 then 1 else -1
    often x (-1) 0 ∧ x 4 ∉ Icc (-1:ℝ) (-1/2) ∪ Icc (-1/2) 0 ∧
    (-1/2:ℝ) ∈ Icc (-1:ℝ) (-1/2) ∩ Icc (-1/2) 0 := by
  intro v
  refine ⟨fun N => ⟨2*N+1,by omega,?_⟩,by norm_num [v],by norm_num⟩
  norm_num [v,show (2*N+1)%2 ≠ 0 by omega]
-- 91:18-25 BisectionRestrictedSplit
theorem p091_l18_corrected (v : SeqR) (i : ℕ) (p : a ≤ b) :
    {j | i < j ∧ v j ∈ Icc a b} =
      {j | i < j ∧ v j ∈ Icc a ((a+b)/2)} ∪
      {j | i < j ∧ v j ∈ Ioc ((a+b)/2) b} := by
  ext j
  simp only [mem_setOf,mem_Icc,mem_union,mem_Ioc]
  constructor
  · rintro ⟨e,g,h⟩
    rcases le_or_gt (v j) ((a+b)/2) with k|k
    · exact .inl ⟨e,g,k⟩
    · exact .inr ⟨e,k,h⟩
  rintro (⟨e,g,h⟩|⟨e,g,h⟩)
  · exact ⟨e,g,by linarith⟩
  · exact ⟨e,by linarith,h⟩

-- 376:10-13 SuccessiveSupremumApproximants
theorem hint_3_4_14 (h : definition_3_2_1 x) (g : IsLUB (x '' Ici 1) a) (e : a ∉ x '' Ici 1) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ (k : ℕ), k ≥ 1 → a-1/(k:ℝ) < x (f k) ∧ x (f k) < a := by
  obtain ⟨u,m,t⟩ := exercise_3_4_14 h g e
  obtain ⟨f,q,b⟩ := selectLater (fun k i => 1 ≤ k → a-1/(k:ℝ) < x i) (by
    intro k N
    by_cases hk : 1 ≤ k
    · obtain ⟨i,hi,hi'⟩ := ((eventually_gt_atTop N).and
        (t.eventually (lt_mem_nhds (sub_lt_self a (by positivity : 0 < 1/(k:ℝ)))))).exists
      exact ⟨u i,hi.trans_le (m.id_le i),fun _ => hi'⟩
    exact ⟨N+1,by omega,fun h' => (hk h').elim⟩)
  refine ⟨f,q,fun k hk => ⟨b k hk,?_⟩⟩
  have p := hk.trans (q.id_le k)
  exact lt_of_le_of_ne (g.1 ⟨f k,p,rfl⟩) (fun h' => e ⟨f k,p,h'⟩)

-- 93:3-5 StrictCauchyCutoff
theorem p093_l03 : CauchySeq x ↔
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∀ m > H, ∀ n > H, |x m-x n| < ε := by
  rw [definition_3_5_1]
  constructor
  · intro h ε he
    obtain ⟨N,g⟩ := h ε he
    exact ⟨N+1,by omega,fun m hm n hn => g _ (by omega) _ (by omega)⟩
  intro h ε he
  obtain ⟨N,_,g⟩ := h ε he
  exact ⟨N+1,fun _ hm _ hn => g _ hm _ hn⟩
-- 93:15-32 ReciprocalPairCutoff
theorem p093_l17 (he : 0 < a) (H m n : ℕ) (p : 2/a < H) (q : H < m) (r : H < n) :
    |1/(m:ℝ)-1/n| < a := by
  have g (i : ℕ) (hi : H < i) : 0 < 1/(i:ℝ) ∧ 1/(i:ℝ) < a/2 := by
    have hipos : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
    have e := (div_lt_iff₀ he).mp (p.trans (by exact_mod_cast hi : (H:ℝ) < i))
    exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  exact abs_lt.mpr (by constructor <;> linarith [g m q,g n r])
-- 96:23-28 ContractiveSequence
def p096_l23 (x : SeqR) := ∃ r, definition_3_5_7 x r

theorem finiteGeometric (c : ℝ) (p : 0 < c) (m n : ℕ) (h : n ≤ m)
    (s : ∀ i ≥ n, |x (i+1)-x i| ≤ c/2^i) : |x m-x n| < 2*c/2^n := by
  have g : |x m-x n| ≤ 2*c/2^n-2*c/2^m := by
    induction m,h using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      refine (abs_sub_le _ (x m) _).trans ?_
      rw [pow_succ (2:ℝ) m,← div_div]
      linarith [s m hm,show 2*c/2^m = 2*(c/2^m) by ring]
  exact g.trans_lt (sub_lt_self _ (by positivity))
-- 95:7-27 MeanCauchyTail
theorem p095_l07 (e : x 1 = 1) (g : x 2 = 2) (s : ∀ n ≥ 1, x (n+2) = (x n+x (n+1))/2)
    (m n : ℕ) (h : n ≤ m) (hn : 1 ≤ n) : |x m-x n| < 4/2^n := by
  have t := (example_3_5_6_a e g s).1
  rw [show (4:ℝ) = 2*2 by norm_num]
  refine finiteGeometric 2 (by norm_num) _ _ h (fun i hi => ?_)
  have u := hn.trans hi
  rw [abs_sub_comm,(t i u).2]
  have r : (2:ℝ)^i = 2^(i-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel u]
  rw [r]; exact le_of_eq (by field_simp)
-- 95:58-75 FactorialCauchyTail
theorem p095_l58 (m n : ℕ) (h : n ≤ m) (hn : 1 ≤ n) :
    |factSum (-1) m-factSum (-1) n| < 1/2^(n-1) := by
  have g := finiteGeometric (x := factSum (-1)) 1 one_pos m n h (by
    intro i _
    simpa [Real.dist_eq,abs_sub_comm,div_pow] using factSteps (by norm_num : |(-1:ℝ)| = 1) i)
  have r : (2:ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  exact g.trans_eq (by rw [r]; field_simp)

-- 78:25-34 RootDifferenceEstimate
theorem p078_l25 (p : 0 < a) (q : 0 ≤ b) :
    Real.sqrt b-Real.sqrt a = (b-a)/(Real.sqrt b+Real.sqrt a) ∧
    |Real.sqrt b-Real.sqrt a| ≤ 1/Real.sqrt a*|b-a| := by
  have t := Real.sqrt_pos.mpr p
  have r := Real.sqrt_nonneg b
  have e : Real.sqrt b-Real.sqrt a = (b-a)/(Real.sqrt b+Real.sqrt a) :=
    (eq_div_iff (by positivity)).mpr (by nlinarith [Real.sq_sqrt p.le,Real.sq_sqrt q])
  refine ⟨e,?_⟩
  rw [e,abs_div,abs_of_pos (by positivity : 0 < Real.sqrt b+Real.sqrt a),
    div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_left (abs_nonneg _) t (by linarith)

-- 78:39-74 RatioGeometricEnvelope
theorem p078_l59 (p : ∀ n ≥ 1, 0 < x n) (h : Lim (ratio x) a) (t : a < b) (g : b < 1) :
    0 ≤ a ∧ 0 < b ∧ b < 1 ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K,
      0 < x (n+1) ∧ x (n+1) < x n*b ∧ x (n+1) < (x K/b^K)*b^(n+1) := by
  have u := theorem_3_2_4 h fun n hn => (div_pos (p (n+1) (by omega)) (p n hn)).le
  have v := u.trans_lt t
  obtain ⟨K,hK,l⟩ := definition_3_1_3.mp h (b-a) (sub_pos.mpr t)
  have w (n : ℕ) (hn : K ≤ n) : x (n+1) < x n*b := by
    rw [mul_comm,← div_lt_iff₀ (p n (hK.trans hn))]
    have r := (abs_lt.mp (l n hn)).2
    unfold ratio at r
    linarith
  refine ⟨u,v,g,K,hK,fun n hn => ⟨p _ (by omega),w n hn,?_⟩⟩
  have y : x n ≤ x K/b^K*b^n := by
    induction n,hn using Nat.le_induction with
    | base => rw [div_mul_cancel₀ _ (by positivity)]
    | succ i hi ih =>
      rw [pow_succ,← mul_assoc]
      exact (w i hi).le.trans (mul_le_mul_of_nonneg_right ih v.le)
  rw [pow_succ,← mul_assoc]
  exact (w n hn).trans_le (mul_le_mul_of_nonneg_right y v.le)

open Finset in
-- 85:20-39 EulerProductForm
theorem p085_l20 (n k : ℕ) (p : 1 ≤ n) (q : k ≤ n) :
    (1/(n:ℝ))^k*n.choose k = (∏ j ∈ range k, (1-(j:ℝ)/n))/k.factorial := by
  have e : (∏ j ∈ range k, (1-(j:ℝ)/n)) = (n.descFactorial k:ℝ)/(n:ℝ)^k := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    calc
      _ = ∏ j ∈ range k, (((n-j:ℕ):ℝ)/(n:ℝ)) := by
        apply prod_congr rfl
        intro j hj
        rw [Nat.cast_sub ((mem_range.mp hj).le.trans q)]
        field_simp <;> ring
      _ = _ := by rw [prod_div_distrib,prod_const,card_range]
  rw [e,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_pow,one_pow]
  field_simp <;> ring

open Finset in
-- 85:41-59 EulerTermComparison
theorem p085_l42 (n k : ℕ) (p : 1 ≤ n) (q : k ≤ n) :
    (1/(n:ℝ))^k*n.choose k ≤ (1/((n:ℝ)+1))^k*(n+1).choose k ∧
    0 < (1/((n:ℝ)+1))^(n+1)*(n+1).choose (n+1) := by
  have e := p085_l20 (n+1) k (by omega) (by omega)
  push_cast at e
  refine ⟨?_,by rw [Nat.choose_self]; positivity⟩
  rw [p085_l20 n k p q,e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine prod_le_prod ?_ ?_
  · intro i hi
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by rw [one_mul]; exact_mod_cast (mem_range.mp hi).le.trans q))
  · intro i _
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) _

open Finset in
-- 85:60-74 EulerFactorialEnvelope
theorem p085_l60 (n k : ℕ) (p : 1 ≤ k) (q : k ≤ n) :
    (1/(n:ℝ))^k*n.choose k ≤ 1/(k.factorial:ℝ) ∧
    1/(k.factorial:ℝ) ≤ 1/2^(k-1) := by
  have h := p.trans q
  constructor
  · rw [p085_l20 n k h q]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine prod_le_one (fun j hj => sub_nonneg.mpr ?_) (fun j _ => sub_le_self _ (by positivity))
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (mem_range.mp hj).le.trans q
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 2^(k-1) ≤ k.factorial by
      simpa [Nat.add_sub_of_le p] using
        (Nat.factorial_mul_pow_le_factorial (m := 1) (n := k-1)))

open Finset in
-- 85:75-78 EulerHalvingSum
theorem p085_l75 (k : ℕ) :
    (∑ i ∈ range k, 1/(2:ℝ)^(i+1)) = 1-1/2^k ∧ (1:ℝ)-1/2^k < 1 := by
  refine ⟨?_,sub_lt_self _ (by positivity)⟩
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,pow_succ]; field_simp <;> ring

def bandStart (d : ℝ) (k : ℕ) := Real.pi/6+d+k*(2*Real.pi)
def bandIndex (d : ℝ) (k : ℕ) := ⌊bandStart d k⌋₊+1

-- 89:52-90:8 FirstBandSelection
theorem p089_l59 (d : ℝ) (p : 0 ≤ d) :
    StrictMono (bandIndex d) ∧ ∀ k,
      IsLeast {n : ℕ | (n:ℝ) ∈ Ioo (bandStart d k) (bandStart d k+2*Real.pi/3)}
        (bandIndex d k) := by
  have g (k : ℕ) := p089_l52 (bandStart d k) (by unfold bandStart; positivity)
  have t (k : ℕ) : bandStart d k < (bandIndex d k:ℝ) ∧
      (bandIndex d k:ℝ) < bandStart d k+2*Real.pi/3 :=
    ⟨(g k).1,by unfold bandIndex; linarith [(g k).2.1]⟩
  refine ⟨strictMono_nat_of_lt_succ ?_,fun k => ⟨t k,fun n hn => (g k).2.2 _ hn.1⟩⟩
  intro k
  have e : bandStart d (k+1) = bandStart d k+2*Real.pi := by unfold bandStart; push_cast; ring
  exact_mod_cast (show (bandIndex d k:ℝ) < bandIndex d (k+1) by
    linarith [(t k).2,(t (k+1)).1,Real.pi_pos])

-- 90:6-12 OppositeSineSelections
theorem p090_l10 (c : ℝ) :
    (∀ k, 1/2 < Real.sin (bandIndex 0 k) ∧ Real.sin (bandIndex Real.pi k) < -1/2) ∧
    ((∀ k, 1/2 ≤ |Real.sin (bandIndex 0 k)-c|) ∨
      ∀ k, 1/2 ≤ |Real.sin (bandIndex Real.pi k)-c|) := by
  have b (k : ℕ) (d : ℝ) (p : 0 ≤ d) :
      (bandIndex d k:ℝ)-d-k*(2*Real.pi) ∈ Ioo (Real.pi/6) (5*Real.pi/6) := by
    have t : (bandIndex d k:ℝ) ∈ Ioo (bandStart d k) (bandStart d k+2*Real.pi/3) :=
      ((p089_l59 d p).2 k).1
    unfold bandStart at t
    constructor <;> linarith [t.1,t.2]
  have g (k : ℕ) : 1/2 < Real.sin (bandIndex 0 k) ∧ Real.sin (bandIndex Real.pi k) < -1/2 := by
    have t := (p089_l49 k (b k Real.pi Real.pi_pos.le)).2
    rw [show (bandIndex Real.pi k:ℝ)-Real.pi-k*(2*Real.pi)+Real.pi+k*(2*Real.pi) =
      bandIndex Real.pi k by ring] at t
    exact ⟨by simpa using (p089_l49 k (b k 0 le_rfl)).1,t⟩
  refine ⟨g,?_⟩
  rcases le_total c 0 with h|h
  · left
    intro k
    linarith [(g k).1,le_abs_self (Real.sin (bandIndex 0 k)-c)]
  · right
    intro k
    linarith [(g k).2,neg_le_abs (Real.sin (bandIndex Real.pi k)-c)]

abbrev RootDifferenceEstimate := @p078_l25
abbrev RatioGeometricEnvelope := @p078_l59
abbrev EulerProductForm := @p085_l20
abbrev EulerTermComparison := @p085_l42
abbrev EulerFactorialEnvelope := @p085_l60
abbrev EulerHalvingSum := @p085_l75
abbrev FirstBandSelection := @p089_l59
abbrev OppositeSineSelections := @p090_l10
abbrev TailCutoffFails := @p069_l40_counterexample
abbrev PositiveTailCutoff := @p069_l40_corrected
abbrev AlternativeCutoff := @p070_l59
abbrev RootErrorByBernoulli := @p070_l62
abbrev SelfRootError := @p071_l39
abbrev FourReciprocalMajorants := @hint_3_1_6
abbrev SummandIdentity := @hint_3_2_3
abbrev MaximumFormula := @hint_3_2_22
abbrev DivergentConstituents := @p076_l49
abbrev ZeroRootObstruction := @p078_l10_counterexample
abbrev NonnegativePrincipalRoot := @p078_l10_corrected
abbrev ProductRuleMissingHypothesis := @exercise_3_2_7_example
abbrev BisectionPartitionObstruction := @p091_l18_counterexample
abbrev BisectionRestrictedSplit := @p091_l18_corrected
abbrev SuccessiveSupremumApproximants := @hint_3_4_14
abbrev StrictCauchyCutoff := @p093_l03
abbrev ReciprocalPairCutoff := @p093_l17
abbrev ContractiveSequence := @p096_l23
abbrev MeanCauchyTail := @p095_l07
abbrev FactorialCauchyTail := @p095_l58

end
end Bartle.RealAnalysis.Chapter03
