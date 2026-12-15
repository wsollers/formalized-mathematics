import Bridger.RealAnalysisConstructive.Chapter06.IntegralTools
import Bridger.RealAnalysisConstructive.Chapter02.Roots

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Filter Topology Chapter04 Chapter05
variable {a b x y : ℝ}

def exercise_6_5_10 (x : ℝ) := area (fun t => 1/t) 1 x
abbrev ilog := exercise_6_5_10

theorem exercise_6_5_10_a (p : 0 < a) (b : ℝ) :
    ilog 1 = 0 ∧ UD ilog (fun t => 1/t) (Icc a b) := by
  have U : UC (fun t => 1/t) (Icc (min a 1) (max b 1)) :=
    contUC (continuousOn_const.div continuousOn_id (fun t i => ((lt_min p one_pos).trans_le i.1).ne'))
  exact ⟨areaSelf _ _,restrictD (theorem_6_3_1 ordConnected_Icc U ⟨min_le_right _ _,le_max_right _ _⟩)
    (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))⟩

lemma logSlope (p : 0 < x) : HasDerivAt ilog (1/x) x :=
  interiorD (exercise_6_5_10_a (half_pos p) (x+1)).2
    (Icc_mem_nhds (half_lt_self p) (by linarith))

theorem exercise_6_5_10_b_hint (p : 0 < a) (q : 0 < x) :
    HasDerivAt (fun t => ilog (a*t)-ilog a-ilog t) 0 x := by
  apply ((((logSlope (mul_pos p q)).comp x ((hasDerivAt_id' x).const_mul a)).sub_const (ilog a)).sub
    (logSlope q)).congr_deriv
  field_simp <;> ring

theorem exercise_6_5_10_b (p : 0 < a) (q : 0 < x) : ilog (a*x) = ilog a+ilog x := by
  have D := compactD (a := min 1 x) (b := max 1 x)
    (fun t i => exercise_6_5_10_b_hint p ((lt_min one_pos q).trans_le i.1)) continuousOn_const
  have A := corollary_6_3_3 ordConnected_Icc D (by simp) left_mem_uIcc right_mem_uIcc
  rw [mul_one,(exercise_6_5_10_a p x).1] at A; linarith

lemma logNat (p : 0 < x) (n : ℕ) : ilog (x^n) = n*ilog x := by
  induction n with
  | zero => simp [(exercise_6_5_10_a p x).1]
  | succ n ih => rw [pow_succ,exercise_6_5_10_b (by positivity) p,ih,Nat.cast_succ]; ring

theorem exercise_6_5_10_c (p : 0 < x) (n : ℤ) : ilog (x^n) = n*ilog x := by
  cases n with
  | ofNat n => simpa using logNat p n
  | negSucc n =>
    have H := exercise_6_5_10_b (pow_pos p (n+1)) (inv_pos.mpr (pow_pos p (n+1)))
    rw [mul_inv_cancel₀ (by positivity),(exercise_6_5_10_a p x).1,logNat p] at H
    rw [zpow_negSucc]; push_cast at *; linarith

theorem exercise_6_5_10_d_hint (p : 0 < x) (q : 0 < y) :
    ilog y-ilog x = area (fun t => 1/t) x y :=
  (corollary_6_3_6 ordConnected_Icc (exercise_6_5_10_a (lt_min p q) (max x y)).2
    left_mem_uIcc right_mem_uIcc).symm

theorem exercise_6_5_10_d (p : 0 < a) (i : a ≤ x) (o : x ≤ y) (j : y ≤ b) :
    1/b*(y-x) ≤ ilog y-ilog x ∧ ilog y-ilog x ≤ 1/a*(y-x) := by
  have D := (exercise_6_5_10_a p b).2
  have A : x ∈ Icc a b := ⟨i,o.trans j⟩
  have B : y ∈ Icc a b := ⟨i.trans o,j⟩
  exact ⟨theorem_6_3_2_2 ordConnected_Icc D
    (fun _ l => one_div_le_one_div_of_le (p.trans_le l.1) l.2) A B o,
    theorem_6_3_2_1 ordConnected_Icc D (fun _ l => one_div_le_one_div_of_le p l.1) A B o⟩

lemma logInc : StrictMonoOn ilog (Ioi 0) := by
  intro x i y j o
  exact sub_pos.mp ((mul_pos (one_div_pos.mpr j) (sub_pos.mpr o)).trans_le
    (exercise_6_5_10_d i le_rfl o.le le_rfl).1)

theorem exercise_6_5_10_e : InjOn ilog (Ioi 0) := logInc.injOn

theorem exercise_6_5_10_f_hint : 1/2+1/3+1/4 ≤ ilog 4 := by
  have L (n : ℝ) (p : 0 < n) := (exercise_6_5_10_d p le_rfl (show n ≤ n+1 by linarith) le_rfl).1
  have A := L 1 one_pos
  have B := L 2 (by norm_num)
  have C := L 3 (by norm_num)
  norm_num at A B C; linarith [(exercise_6_5_10_a one_pos 4).1]

theorem exercise_6_5_10_f : 1 < ilog 4 := by linarith [exercise_6_5_10_f_hint]

theorem p237_l20 : ilog 2 < 1 ∧ 1 < ilog 3 := by
  have A := (exercise_6_5_10_d (a := 1) one_pos le_rfl (show (1:ℝ) ≤ 3/2 by norm_num) le_rfl).2
  have B := (exercise_6_5_10_d (a := 3/2) (by norm_num) le_rfl (show (3:ℝ)/2 ≤ 2 by norm_num) le_rfl).2
  have C := (exercise_6_5_10_d one_pos le_rfl (show (1:ℝ) ≤ 6/5 by norm_num) le_rfl).1
  have D := logInc (show (6/5:ℝ)^6 ∈ Ioi 0 by norm_num) (show (3:ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
  rw [logNat (by norm_num)] at D
  norm_num at D
  constructor <;> linarith [(exercise_6_5_10_a one_pos 4).1]

lemma logSection (p : 0 < a) (o : a ≤ b) (k : x ∈ Icc (ilog a) (ilog b)) :
    ∃ y ∈ Icc a b, ilog y = x := by
  obtain ⟨g,h,_⟩ := corollary_6_3_15 o (exercise_6_5_10_a p b).2 (one_div_pos.mpr (p.trans_le o))
    (fun _ j => one_div_le_one_div_of_le (p.trans_le j.1) j.2)
  exact ⟨_,h.1.1 k,h.1.2 k⟩

theorem exercise_6_5_10_g : ∃ e ∈ Ioo (2:ℝ) 3, ilog e = 1 := by
  obtain ⟨e,i,j⟩ := logSection (a := 2) (b := 3) (by norm_num) (by norm_num)
    ⟨p237_l20.1.le,p237_l20.2.le⟩
  exact ⟨e,⟨i.1.lt_of_ne (by intro h; rw [← h] at j; exact p237_l20.1.ne j),
    i.2.lt_of_ne (by intro h; rw [h] at j; exact p237_l20.2.ne j.symm)⟩,j⟩

lemma logBracket (x y : ℝ) : ∃ a b, 0 < a ∧ a ≤ b ∧ ilog a ≤ x ∧ y ≤ ilog b := by
  obtain ⟨e,i,j⟩ := exercise_6_5_10_g
  have p : 0 < e := by linarith [i.1]
  obtain ⟨n,h⟩ := exists_nat_gt (max (-x) y)
  refine ⟨e^(-(n:ℤ)),e^n,by positivity,?_,?_,?_⟩
  · rw [zpow_neg,zpow_natCast]
    have H := one_le_pow₀ (show 1 ≤ e by linarith [i.1]) (n := n)
    exact (inv_le_one_of_one_le₀ H).trans H
  · rw [exercise_6_5_10_c p,j]; push_cast; linarith [(max_lt_iff.mp h).1]
  · rw [logNat p,j]; linarith [(max_lt_iff.mp h).2]

lemma logOnto (x : ℝ) : ∃ t > 0, ilog t = x := by
  obtain ⟨a,b,p,o,i,j⟩ := logBracket x x
  obtain ⟨t,k,h⟩ := logSection p o ⟨i,j⟩
  exact ⟨t,p.trans_le k.1,h⟩

def p237_l24 (x : ℝ) := (logOnto x).choose
abbrev iexp := p237_l24

lemma iexpPos (x : ℝ) : 0 < iexp x := (logOnto x).choose_spec.1
lemma logExp (x : ℝ) : ilog (iexp x) = x := (logOnto x).choose_spec.2

theorem exercise_6_5_10_h (a b : ℝ) : UD iexp iexp (Icc a b) ∧ iexp 1 ∈ Ioo (2:ℝ) 3 := by
  obtain ⟨l,r,p,o,i,j⟩ := logBracket a b
  obtain ⟨g,h,_,D⟩ := corollary_6_3_15 o (exercise_6_5_10_a p r).2 (one_div_pos.mpr (p.trans_le o))
    (fun _ t => one_div_le_one_div_of_le (p.trans_le t.1) t.2)
  have m := Icc_subset_Icc i j
  have E : EqOn g iexp (Icc a b) := fun x k => exercise_6_5_10_e
    (p.trans_le (h.1.1 (m k)).1) (iexpPos x) ((h.1.2 (m k)).trans (logExp x).symm)
  obtain ⟨e,t,k⟩ := exercise_6_5_10_g
  exact ⟨replaceD (restrictD D m) E (fun x z => by simp [E z]),by
    rwa [exercise_6_5_10_e (iexpPos 1) (show 0 < e by linarith [t.1]) ((logExp 1).trans k.symm)]⟩

theorem exercise_6_5_10_i_hint (a b) : ilog (iexp a*iexp b) = a+b := by
  rw [exercise_6_5_10_b (iexpPos a) (iexpPos b),logExp,logExp]

theorem exercise_6_5_10_i (a b) : iexp (a+b) = iexp a*iexp b :=
  exercise_6_5_10_e (iexpPos _) (mul_pos (iexpPos a) (iexpPos b))
    ((logExp _).trans (exercise_6_5_10_i_hint a b).symm)

lemma expNat (a : ℝ) (n : ℕ) : iexp (n*a) = (iexp a)^n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    exact exercise_6_5_10_e (iexpPos _) (mem_Ioi.mpr one_pos) ((logExp _).trans (exercise_6_5_10_a one_pos 1).1.symm)
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,exercise_6_5_10_i,ih,pow_succ]

theorem exercise_6_5_10_j (n : ℕ) : iexp n = iexp 1^n := by simpa using expNat 1 n

theorem exercise_6_5_10_k {n : ℕ} (q : 0 < n) :
    iexp (1/(n:ℝ))^n = iexp 1 ∧ iexp (1/(n:ℝ)) = Chapter02.root n (iexp 1) := by
  have H : iexp (1/(n:ℝ))^n = iexp 1 := by rw [← expNat,mul_one_div_cancel (by positivity)]
  exact ⟨H,Chapter02.rootBridge q (iexpPos _).le H⟩

theorem exercise_6_5_10_l_hint (m : ℕ) {n : ℕ} (q : 0 < n) :
    iexp ((m:ℝ)/n) = Chapter02.root n (iexp 1)^m := by
  rw [← (exercise_6_5_10_k q).2,← expNat]; congr 1; ring

theorem exercise_6_5_10_l (a b : ℚ) :
    Extension iexp (rationals a b) (Icc a b) ∧
    (∀ q : ℚ, iexp q = Chapter02.root q.den (iexp 1)^q.num) ∧
    ∀ G, UC G (Icc (a:ℝ) b) →
      (∀ q ∈ Icc a b, G q = Chapter02.root q.den (iexp 1)^q.num) → EqOn G iexp (Icc a b) := by
  have D := example_4_2_10_interval a b
  have U := contUC (continuousD (exercise_6_5_10_h a b).1)
  have Q (q : ℚ) : iexp q = Chapter02.root q.den (iexp 1)^q.num := by
    rw [← (exercise_6_5_10_k q.den_pos).2]
    apply exercise_6_5_10_e (iexpPos _) (zpow_pos (iexpPos _) _)
    rw [exercise_6_5_10_c (iexpPos _),logExp,logExp,Rat.cast_def]
    ring
  refine ⟨corollary_4_2_12 (restrictUC U D.1),Q,fun G v h => p168_l04 D v U ?_⟩
  rintro _ ⟨q,i,rfl⟩
  exact (h q i).trans (Q q).symm

abbrev FreshLogarithm := @exercise_6_5_10
abbrev FreshLogDerivative := @exercise_6_5_10_a
abbrev LogProductHint := @exercise_6_5_10_b_hint
abbrev FreshLogProduct := @exercise_6_5_10_b
abbrev IntegerLogPower := @exercise_6_5_10_c
abbrev IntegralLogChange := @exercise_6_5_10_d_hint
abbrev LogSlopeBounds := @exercise_6_5_10_d
abbrev LogInjective := @exercise_6_5_10_e
abbrev ThreeCellLowerBound := @exercise_6_5_10_f_hint
abbrev LogFour := @exercise_6_5_10_f
abbrev RefinedLogBracket := @p237_l20
abbrev ConstructEuler := @exercise_6_5_10_g
abbrev FreshExponential := @p237_l24
abbrev SelfDerivative := @exercise_6_5_10_h
abbrev FreshAdditionHint := @exercise_6_5_10_i_hint
abbrev FreshAddition := @exercise_6_5_10_i
abbrev FreshIntegerExponential := @exercise_6_5_10_j
abbrev FreshRootExponential := @exercise_6_5_10_k
abbrev RationalRepetition := @exercise_6_5_10_l_hint
abbrev RealExtension := @exercise_6_5_10_l

end
end Bridger.RealAnalysisConstructive.Chapter06
