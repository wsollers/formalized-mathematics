import Zorich.MathematicalAnalysis1.Chapter03.Existence
import Zorich.MathematicalAnalysis1.Chapter02.InductionProblems
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology

-- 124:67-125:13 definition FractionValue | Evaluation from the bottom; the auxiliary empty tail contributes zero.
def p124_l67 : List ℕ → ℝ
  | [] => 0
  | a :: l => a + (p124_l67 l)⁻¹

def regularCF : List ℕ → Prop
  | [] => False
  | [_] => True
  | _ :: b :: l => 0 < b ∧ regularCF (b :: l) ∧ (l = [] → 1 < b)

lemma cfGreater {b : ℕ} {l : List ℕ} (h : 0 < b) (r : regularCF (b :: l))
    (u : l = [] → 1 < b) : 1 < p124_l67 (b :: l) := by
  cases l with
  | nil => simpa [p124_l67] using (show (1:ℝ) < b by exact_mod_cast u rfl)
  | cons c l =>
    have p := r.1
    have t := cfGreater p r.2.1 r.2.2
    rw [p124_l67]
    exact lt_add_of_le_of_pos (by exact_mod_cast h) (inv_pos.mpr (zero_lt_one.trans t))
termination_by l.length

lemma cfHead (a : ℕ) (l : List ℕ) (h : regularCF (a::l)) :
    (a:ℝ) ≤ p124_l67 (a::l) ∧ p124_l67 (a::l) < a+1 := by
  cases l with
  | nil => simp [p124_l67]
  | cons b l =>
    have p := cfGreater h.1 h.2.1 h.2.2
    rw [p124_l67]
    exact ⟨le_add_of_nonneg_right (inv_pos.mpr (zero_lt_one.trans p)).le,
      add_lt_add_right (inv_lt_one_of_one_lt₀ p) _⟩

lemma cfUnique (l r : List ℕ) (hl : regularCF l) (hr : regularCF r)
    (e : p124_l67 l = p124_l67 r) : l = r := by
  induction l generalizing r with
  | nil => exact False.elim hl
  | cons a l ih =>
    cases r with
    | nil => exact False.elim hr
    | cons b r =>
      have m := cfHead a l hl
      have n := cfHead b r hr
      have w : a = b := by
        have t : a < b+1 := by exact_mod_cast (show (a:ℝ) < b+1 by linarith)
        have s : b < a+1 := by exact_mod_cast (show (b:ℝ) < a+1 by linarith)
        omega
      subst b
      rw [p124_l67,p124_l67,add_right_inj,inv_inj] at e
      cases l <;> cases r
      · rfl
      · have t := cfGreater hr.1 hr.2.1 hr.2.2
        change (0:ℝ) = _ at e; linarith
      · have t := cfGreater hl.1 hl.2.1 hl.2.2
        change _ = (0:ℝ) at e; linarith
      · exact congrArg (List.cons a) (ih _ hl.2.1 hr.2.1 e)

-- 125:15-45 counterexample SmallProperFraction | With a positive first quotient even one half is excluded.
theorem exercise_3_1_4_a_obstruction (a : ℕ) (l : List ℕ) (p : 0 < a) (h : regularCF (a::l)) :
    p124_l67 (a::l) ≠ 1/2 := by
  linarith [(cfHead a l h).1,show (1:ℝ) ≤ a by exact_mod_cast p]

lemma cfEuclid (m n : ℕ) (p : 0 < n) :
    ∃ l, regularCF l ∧ p124_l67 l = (m:ℝ)/n := by
  have d : (m:ℝ) = (m/n:ℕ)*(n:ℝ)+(m%n:ℕ) := by
    exact_mod_cast (show m = m/n*n+m%n by rw [mul_comm, Nat.div_add_mod])
  by_cases z : m%n = 0
  · refine ⟨[m/n],trivial,?_⟩
    rw [z,Nat.cast_zero,add_zero] at d
    simpa [p124_l67] using (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr d.symm
  have s := Nat.mod_lt m p
  obtain ⟨l,h,e⟩ := cfEuclid n (m%n) (Nat.pos_of_ne_zero z)
  cases l with
  | nil => exact False.elim h
  | cons b r =>
    have k : 1 < p124_l67 (b::r) := by
      rw [e,one_lt_div (by positivity)]; exact_mod_cast s
    have t : 0 < b := by
      by_contra! v
      have := (cfHead b r h).2
      simp [Nat.eq_zero_of_le_zero v] at this k
      linarith
    refine ⟨(m/n)::b::r,⟨t,h,?_⟩,?_⟩
    · rintro rfl
      simp [p124_l67] at k
      exact_mod_cast k
    · rw [p124_l67,e,inv_div,eq_div_iff (by positivity)]
      field_simp; linarith
termination_by n
decreasing_by exact Nat.mod_lt _ p

-- 125:15-45 correction EuclideanFraction | Permit zero only in first position and enforce the final quotient rule.
theorem exercise_3_1_4_a_corrected (m n : ℕ) (_ : 0 < m) (p : 0 < n) :
    ∃! l, regularCF l ∧ p124_l67 l = (m:ℝ)/n := by
  obtain ⟨l,h,e⟩ := cfEuclid m n p
  exact ⟨l,⟨h,e⟩,fun r k => cfUnique _ _ k.1 h (k.2.trans e.symm)⟩

variable (q : ℕ → ℕ)

def P : ℕ → ℕ
  | 0 => 1
  | 1 => q 0
  | n+2 => P (n+1)*q (n+1)+P n
def Q : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => Q (n+1)*q (n+1)+Q n
def R (n : ℕ) : ℝ := P q n/(Q q n:ℝ)
def fractions (n : ℕ) := R q (n+1)

lemma qGrowth (p : ∀ n, 0 < q n) (n : ℕ) :
    Q q n ≤ Q q (n+1) ∧ n ≤ Q q (n+1) ∧ 0 < Q q (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => simp [Q]; exact ⟨p 1,p 1⟩
  | more n a b =>
    rw [Q.eq_3 q (n+1)]
    have h := Nat.le_mul_of_pos_right (Q q (n+1+1)) (p (n+1+1))
    change Q q (n+1+1) ≤ _ ∧ _ ∧ _
    omega

def evalTail : ℕ → ℝ → ℝ
  | 0,t => t
  | n+1,t => evalTail n (q n + t⁻¹)

lemma tailTransform (p : ∀ n, 0 < q n) (n : ℕ) (t : ℝ) (h : 0 < t) :
    evalTail q (n+1) t =
      (P q (n+1)*t+P q n)/(Q q (n+1)*t+Q q n) := by
  induction n generalizing t with
  | zero => simp [evalTail,P,Q]; field_simp
  | succ n ih =>
    have := p (n+1)
    rw [evalTail,ih _ (by positivity),P.eq_3 q n,Q.eq_3 q n]
    push_cast
    have := (qGrowth q p n).2.2
    field_simp; ring

-- 125:50-57 counterexample MissingUnit | At the second stage the printed numerator misses one.
theorem exercise_3_1_4_c_obstruction : (1:ℝ)+1/2 ≠ 1*2/2 := by norm_num

-- 125:50-57 correction CorrectContinuants | Numerator and denominator recurrences compute the nested expression.
theorem exercise_3_1_4_c_corrected (p : ∀ n, 0 < q n) :
    P q 1 = q 0 ∧ P q 2 = q 0*q 1+1 ∧ Q q 1 = 1 ∧ Q q 2 = q 1 ∧
    ∀ n, evalTail q n (q n) = fractions q n := by
  refine ⟨rfl,rfl,rfl,by simp [Q],?_⟩
  rintro (_|n)
  · simp [fractions,R,P,Q,evalTail]
  · rw [tailTransform q p n _ (by exact_mod_cast p (n+1)),fractions,R,P.eq_3 q n,Q.eq_3 q n]
    push_cast; rfl

lemma detCF (n : ℕ) : (P q (n+1):ℝ)*Q q n-(P q n:ℝ)*Q q (n+1) = (-1:ℝ)^(n+1) := by
  induction n with
  | zero => norm_num [P,Q]
  | succ n ih =>
    rw [P.eq_3 q n,Q.eq_3 q n,pow_succ _ (n+1)]
    push_cast; linarith

-- 126:4-8 exercise SuccessiveDifference | Determinant one in magnitude with alternating signs.
theorem exercise_3_1_4_d (p : ∀ n, 0 < q n) (n : ℕ) :
    R q (n+2)-R q (n+1) = (-1:ℝ)^(n+2)/(Q q (n+2)*(Q q (n+1):ℝ)) := by
  have h := (qGrowth q p n).2.2
  have k := (qGrowth q p (n+1)).2.2
  rw [R,R,div_sub_div _ _ (by positivity) (by positivity),mul_comm (Q q (n+2) : ℝ) (P q (n+1)),detCF]

lemma betweenCF (p : ∀ n, 0 < q n) (n : ℕ) :
    (fractions q n < fractions q (n+2) ∧ fractions q (n+2) < fractions q (n+1)) ∨
    (fractions q (n+1) < fractions q (n+2) ∧ fractions q (n+2) < fractions q n) := by
  have a := (qGrowth q p n).2.2
  have b := (qGrowth q p (n+1)).2.2
  have c := p (n+2)
  have t : fractions q n ≠ fractions q (n+1) := by
    intro e
    have k := exercise_3_1_4_d q p n
    change R q (n+1) = R q (n+2) at e
    rw [e,sub_self] at k
    exact (div_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) (by positivity)) k.symm
  rcases t.lt_or_gt with u|u
  · left
    unfold fractions R at *
    rw [P.eq_3 q (n+1),Q.eq_3 q (n+1)]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at u
    constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;>
      nlinarith [mul_lt_mul_of_pos_right u (show (0:ℝ) < q (n+2) by positivity)]
  · right
    unfold fractions R at *
    rw [P.eq_3 q (n+1),Q.eq_3 q (n+1)]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at u
    constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;>
      nlinarith [mul_lt_mul_of_pos_right u (show (0:ℝ) < q (n+2) by positivity)]

lemma bracket (p : ∀ n, 0 < q n) (n : ℕ) :
    fractions q (2*n) < fractions q (2*n+2) ∧
    fractions q (2*n+2) < fractions q (2*n+3) ∧
    fractions q (2*n+3) < fractions q (2*n+1) := by
  have h : fractions q (2*n) < fractions q (2*n+1) := by
    apply sub_pos.mp
    rw [fractions,fractions,exercise_3_1_4_d q p (2*n),
      show 2*n+2 = 2*(n+1) by omega,pow_mul]
    have a := (qGrowth q p (2*n)).2.2
    have b := (qGrowth q p (2*n+1)).2.2
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    norm_num; positivity
  rcases betweenCF q p (2*n) with u|u <;> rcases betweenCF q p (2*n+1) with v|v <;>
    first | exact ⟨u.1,v.1,v.2⟩ | linarith

-- 125:46-49 counterexample LastConvergent | At the final convergent strict bracketing cannot hold.
theorem exercise_3_1_4_b_obstruction : ¬ ((3:ℝ)/2 < 1+1/2) := by norm_num

-- 125:46-49 correction ProperBrackets | The odd and even chains strictly nest, with a strict bracket for every later value.
theorem exercise_3_1_4_b_corrected (p : ∀ n, 0 < q n) (n : ℕ) :
    fractions q (2*n) < fractions q (2*n+2) ∧ fractions q (2*n+3) < fractions q (2*n+1) ∧
    ∀ k ≥ 2*n+2, fractions q (2*n) < fractions q k ∧ fractions q k < fractions q (2*n+1) := by
  obtain ⟨h,i,j⟩ := bracket q p n
  refine ⟨h,j,?_⟩
  have u (m : ℕ) (r : n < m) :
      fractions q (2*n) < fractions q (2*m) ∧ fractions q (2*m+1) < fractions q (2*n+1) := by
    induction m, r using Nat.le_induction with
    | base => simpa [mul_add] using And.intro h j
    | succ m _ ih =>
      obtain ⟨a,_,b⟩ := bracket q p m
      simpa [mul_add,add_assoc] using And.intro (ih.1.trans a) (b.trans ih.2)
  intro k hk
  obtain ⟨a,b⟩ := u (k/2) (by omega)
  have t := bracket q p (k/2)
  have c := t.1.trans (t.2.1.trans t.2.2)
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with e|e
  · rw [e]; exact ⟨a,c.trans b⟩
  · rw [e]; exact ⟨a.trans c,b⟩

lemma widthCF (p : ∀ n, 0 < q n) (n : ℕ) :
    |fractions q (n+1)-fractions q n| = 1/(Q q (n+2)*(Q q (n+1):ℝ)) := by
  rw [fractions,fractions,exercise_3_1_4_d q p,abs_div,abs_pow,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ Q q (n+2)*(Q q (n+1):ℝ))]
  simp

lemma cfWindow (p : ∀ n, 0 < q n) (n : ℕ) {k : ℕ} (hk : 2*n ≤ k) :
    fractions q (2*n) ≤ fractions q k ∧ fractions q k ≤ fractions q (2*n+1) := by
  obtain ⟨h,t,r⟩ := bracket q p n
  have a := h.trans (t.trans r)
  rcases (show k = 2*n ∨ k = 2*n+1 ∨ 2*n+2 ≤ k by omega) with e|e|e
  · subst k; exact ⟨le_rfl,a.le⟩
  · subst k; exact ⟨a.le,le_rfl⟩
  · have l := (exercise_3_1_4_b_corrected q p n).2.2 k e
    exact ⟨l.1.le,l.2.le⟩

-- 126:9-9 exercise InfiniteFraction | The nested brackets have vanishing width and determine a unique real.
theorem exercise_3_1_4_e (p : ∀ n, 0 < q n) : ∃! x, Tendsto (fractions q) atTop (𝓝 x) := by
  have h : CauchySeq (fractions q) := by
    apply definition_3_1_7.mpr
    intro ε e
    obtain ⟨n,b⟩ := (example_3_1_1.1.eventually (gt_mem_nhds e)).exists
    have w := widthCF q p (2*n)
    have d : rank n ≤ Q q (2*n+2)*(Q q (2*n+1):ℝ) := by
      unfold rank
      exact_mod_cast (show n+1 ≤ Q q (2*n+2)*Q q (2*n+1) from
        (show n+1 ≤ 2*n+1 by omega).trans ((qGrowth q p (2*n+1)).2.1.trans
          (Nat.le_mul_of_pos_right _ (qGrowth q p (2*n)).2.2)))
    have v := (one_div_le_one_div_of_le (rank_pos n) d).trans_lt b
    rw [← w,abs_lt] at v
    refine ⟨2*n,fun i hi j hj => ?_⟩
    have l := cfWindow q p n hi.le
    have r := cfWindow q p n hj.le
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨x,t⟩ := theorem_3_1_4.mpr h
  exact ⟨x,t,fun _ v => tendsto_nhds_unique v t⟩

-- 126:10-10 exercise IrrationalFraction | A rational in every bracket would give a positive integral cross-difference smaller than one.
theorem exercise_3_1_4_f (p : ∀ n, 0 < q n) {x : ℝ} (h : Tendsto (fractions q) atTop (𝓝 x)) :
    Irrational x := by
  have interior (i : ℕ) : fractions q (2*i) < x ∧ x < fractions q (2*i+1) := by
    have t := bracket q p i
    have l := (eventually_ge_atTop (2*(i+1))).mono fun k hk => cfWindow q p (i+1) hk
    have v := ge_of_tendsto h (l.mono fun k u => u.1)
    have w := le_of_tendsto h (l.mono fun k u => u.2)
    rw [show 2*(i+1) = 2*i+2 by omega] at v w
    exact ⟨t.1.trans_le v,w.trans_lt t.2.2⟩
  rintro ⟨r,rfl⟩
  let n := 2*r.den
  obtain ⟨l,u⟩ := interior r.den
  have s : (r:ℝ)-fractions q n < 1/(Q q (n+2)*(Q q (n+1):ℝ)) :=
    (sub_lt_sub_right u _).trans_le ((le_abs_self _).trans_eq (widthCF q p n))
  have t : fractions q n < (r:ℝ) := l
  have d := r.den_pos
  have v := (qGrowth q p n).2.2
  have b : r.den < Q q (n+2) :=
    lt_of_lt_of_le (by unfold n; omega) (qGrowth q p (n+1)).2.1
  have z : 0 < Q q (n+2) := lt_trans d b
  rw [fractions,R,Rat.cast_def,div_lt_div_iff₀ (by positivity) (by positivity)] at t
  have k : (P q (n+1):ℤ)*r.den+1 ≤ r.num*(Q q (n+1):ℤ) :=
    Int.add_one_le_of_lt (by exact_mod_cast t)
  have j : (P q (n+1):ℝ)*r.den+1 ≤ (r.num:ℝ)*Q q (n+1) := by exact_mod_cast k
  have y : 1/(r.den*(Q q (n+1):ℝ)) ≤ (r:ℝ)-fractions q n := by
    rw [fractions,R,Rat.cast_def]
    field_simp; linarith
  exact (y.trans_lt s).not_ge (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast b.le) (by positivity)))

def ones : ℕ → ℕ := fun _ => 1
lemma fibCF (n : ℕ) : P ones n = Nat.fib (n+1) ∧ Q ones n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P,Q]
  | one => simp [P,Q,ones]
  | more n a b =>
    rw [P,Q,ones,b.1,b.2,a.1,a.2,Nat.fib_add_two (n := n+1),Nat.fib_add_two (n := n)]
    simp [add_comm]

-- 126:23-44 exercise FibonacciDenominators | Identify both continuants and use Binet's formula.
theorem exercise_3_1_4_h (n : ℕ) :
    P ones n = Nat.fib (n+1) ∧ Q ones n = Nat.fib n ∧
    (Q ones n:ℝ) = (Real.goldenRatio^n-Real.goldenConj^n)/Real.sqrt 5 :=
  ⟨(fibCF n).1,(fibCF n).2,by rw [(fibCF n).2,Real.coe_fib_eq]⟩

lemma goldenError (n : ℕ) :
    fractions ones n-Real.goldenRatio = Real.goldenConj^(n+1)/(Q ones (n+1):ℝ) := by
  have h := (qGrowth ones (fun _ => one_pos) n).2.2
  rw [fractions,R,div_sub' (by positivity),(fibCF _).1,(fibCF _).2,
    mul_comm _ Real.goldenRatio,Real.fib_succ_sub_goldenRatio_mul_fib]

-- 126:11-22 exercise GoldenFraction | The error is bounded in magnitude by a decaying conjugate power.
theorem exercise_3_1_4_g : Tendsto (fractions ones) atTop (𝓝 Real.goldenRatio) := by
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj,Real.goldenConj_neg.trans zero_lt_one⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (h.comp (tendsto_add_atTop_nat 1)) ε he] with n hn
  simp only [Function.comp_apply,Real.dist_eq,sub_zero] at hn
  rw [Real.dist_eq,goldenError,abs_div,abs_of_nonneg (Nat.cast_nonneg (Q ones (n+1)) : (0:ℝ) ≤ _)]
  exact lt_of_le_of_lt (div_le_self (abs_nonneg _)
    (by exact_mod_cast (qGrowth ones (fun _ => one_pos) n).2.2)) hn

-- 126:45-57 counterexample GoldenLowerFailure | Rank two, with denominator one, violates the proposed bound.
theorem exercise_3_1_4_i_obstruction :
    |Real.goldenRatio-fractions ones 1| < 1/((Q ones 2:ℝ)^2*Real.sqrt 5) := by
  have p := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  norm_num [Real.goldenRatio,fractions,R,P,Q,ones]
  rw [abs_lt]; constructor <;> field_simp <;> nlinarith

-- 126:45-57 correction GoldenErrorParity | The normalized error alternates about one; quadratic decay is unlike Liouville approximation.
theorem exercise_3_1_4_i_corrected (n : ℕ) :
    |Real.goldenRatio-fractions ones n| * (Q ones (n+1):ℝ)^2*Real.sqrt 5 =
      1-(-1:ℝ)^(n+1)*Real.goldenConj^(2*(n+1)) := by
  have h := (qGrowth ones (fun _ => one_pos) n).2.2
  have p := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)
  rw [abs_sub_comm,goldenError,abs_div,abs_of_nonneg (Nat.cast_nonneg (Q ones (n+1)) : (0:ℝ) ≤ _),abs_pow,
    abs_of_neg Real.goldenConj_neg]
  have u : (Q ones (n+1):ℝ)*Real.sqrt 5 =
      Real.goldenRatio^(n+1)-Real.goldenConj^(n+1) :=
    (eq_div_iff p.ne').mp (exercise_3_1_4_h _).2.2
  have k : (-Real.goldenConj)^(n+1)*Real.goldenRatio^(n+1) = 1 := by
    rw [← mul_pow,neg_mul,mul_comm,Real.goldenRatio_mul_goldenConj,neg_neg,one_pow]
  have cancel (a b c : ℝ) (hb : 0 < b) : a/b*b^2*c = a*(b*c) := by field_simp
  rw [cancel _ _ _ (by positivity),u]
  rw [mul_sub,k,neg_eq_neg_one_mul,mul_pow,show 2*(n+1) = n+1+(n+1) by omega,pow_add]
  ring

-- 126:56-57 claim GoldenNotLiouville | The golden ratio satisfies a nonzero quadratic, excluding the arbitrary exponents of the earlier approximation criterion.
theorem p126_l56 : ¬ Zorich.MathematicalAnalysis1.Chapter02.p088_l17 Real.goldenRatio := by
  intro h
  apply Zorich.MathematicalAnalysis1.Chapter02.exercise_2_2_11_b h
  refine ⟨Polynomial.X^2-Polynomial.X-1,?_,?_⟩
  · intro z
    have t := congrArg (Polynomial.eval (0:ℚ)) z
    norm_num at t
  · simp [Real.goldenRatio_sq] <;> ring

abbrev GoldenNotLiouville := @p126_l56

abbrev FractionValue := @p124_l67
abbrev SmallProperFraction := @exercise_3_1_4_a_obstruction
abbrev EuclideanFraction := @exercise_3_1_4_a_corrected
abbrev MissingUnit := @exercise_3_1_4_c_obstruction
abbrev CorrectContinuants := @exercise_3_1_4_c_corrected
abbrev SuccessiveDifference := @exercise_3_1_4_d
abbrev LastConvergent := @exercise_3_1_4_b_obstruction
abbrev ProperBrackets := @exercise_3_1_4_b_corrected
abbrev InfiniteFraction := @exercise_3_1_4_e
abbrev IrrationalFraction := @exercise_3_1_4_f
abbrev FibonacciDenominators := @exercise_3_1_4_h
abbrev GoldenFraction := @exercise_3_1_4_g
abbrev GoldenLowerFailure := @exercise_3_1_4_i_obstruction
abbrev GoldenErrorParity := @exercise_3_1_4_i_corrected

end
end Zorich.MathematicalAnalysis1.Chapter03
