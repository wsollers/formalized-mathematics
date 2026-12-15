import Bridger.RealAnalysisConstructive.Chapter03.Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology
variable {s t : SeqR} {r l x : ℝ} {M : ℕ}

def ratio (s : SeqR) (n : ℕ) := s (n+1)/s n
lemma ratioBounds {n : ℕ} (h : 0 < s n) :
    (l ≤ ratio s n ∧ ratio s n ≤ r) ↔ (l*s n ≤ s (n+1) ∧ s (n+1) ≤ r*s n) :=
  and_congr (le_div_iff₀ h) (div_le_iff₀ h)

theorem p135_l38 (h : ∀ i ≥ M, s i ≠ 0) (n : ℕ) :
    s (M+n) = s M * ∏ i ∈ range n, ratio s (M+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,prod_range_succ,← mul_assoc,← ih,ratio,mul_div_cancel₀ _ (h _ (Nat.le_add_right _ _))]

theorem p135_l79_counterexample : (1:ℝ)/2 ≠ 1 * ∏ _i ∈ range 0, (1:ℝ)/2 := by norm_num
theorem p136_l03 (p : 0 ≤ l) (u : 0 ≤ r)
    (h : ∀ i ≥ M, l*s i ≤ s (i+1) ∧ s (i+1) ≤ r*s i) (n : ℕ) :
    s M*l^n ≤ s (M+n) ∧ s (M+n) ≤ s M*r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have v := h (M+n) (Nat.le_add_right _ _)
    change s M*l^(n+1) ≤ s (M+n+1) ∧ s (M+n+1) ≤ s M*r^(n+1)
    rw [pow_succ,pow_succ]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ih.1 p,
      mul_le_mul_of_nonneg_left ih.2 u]

theorem p136_l29_counterexample : (∑ _i ∈ range 1, (1:ℝ)) ≠ ∑ i ∈ range 3, (1/2:ℝ)^i := by
  norm_num [sum_range_succ]
theorem p136_l29_corrected (s : SeqR) (M n : ℕ) :
    pref s (M+n)-pref s M = ∑ i ∈ range n, s (M+i) := by
  rw [p132_l03,add_sub_cancel_left]; rfl

lemma prefLe (h : ∀ i, s i ≤ t i) (n : ℕ) : pref s n ≤ pref t n :=
  sum_le_sum fun i _ => h i
theorem theorem_3_3_22 (p : 0 ≤ l) (u : l ≤ r) (q : r < 1)
    (a : 0 ≤ s M) (h : ∀ i ≥ M, l*s i ≤ s (i+1) ∧ s (i+1) ≤ r*s i) :
    ∃ S, SumTo s S ∧ s M/(1-l) ≤ S-pref s M ∧ S-pref s M ≤ s M/(1-r) := by
  have v := p136_l03 p (p.trans u) h
  have b := corollary_3_3_9 (s M) (show |r| < 1 by rwa [abs_of_nonneg (p.trans u)])
  have c := corollary_3_3_9 (s M) (show |l| < 1 by rw [abs_of_nonneg p]; exact u.trans_lt q)
  have d : Conv (tail s M) := theorem_3_3_17_1
    (Eventually.of_forall fun i => by
      rw [tail,abs_of_nonneg ((mul_nonneg a (pow_nonneg p i)).trans (v i).1)]
      exact (v i).2) ⟨_,b⟩
  obtain ⟨S,k⟩ := (proposition_3_3_11_1 s M).mpr d
  have w := (proposition_3_3_11_2 s M S).mp k
  exact ⟨S,k,le_of_tendsto_of_tendsto' c w (prefLe (fun i => (v i).1)),
    le_of_tendsto_of_tendsto' w b (prefLe (fun i => (v i).2))⟩

theorem proposition_3_3_21 (u : 0 ≤ r) (q : r < 1) (a : ∀ i ≥ M, 0 ≤ s i)
    (h : ∀ i ≥ M, s (i+1) ≤ r*s i) :
    Lim s 0 ∧ ∃ S, SumTo s S ∧ ∀ m ≥ M, pref s (m+1) ≤ S ∧
      S ≤ pref s (m+1)+s (m+1)/(1-r) := by
  have k (n : ℕ) (p : M ≤ n) :=
    theorem_3_3_22 le_rfl u q (a n p) fun i t =>
      ⟨by rw [zero_mul]; exact a _ (by omega),h _ (by omega)⟩
  obtain ⟨S,l,_⟩ := k M le_rfl
  refine ⟨(proposition_3_3_13 ⟨S,l⟩).1,S,l,fun m p => ?_⟩
  obtain ⟨T,v,b,c⟩ := k (m+1) (by omega)
  rw [tendsto_nhds_unique v l] at b c
  simp only [sub_zero,div_one] at b
  constructor <;> linarith [a (m+1) (by omega)]

theorem p136_l08 (a : ∀ i ≥ M, 0 < s i) (h : ∀ i ≥ M, ratio s i ≤ r)
    (n : ℕ) : 0 < r ∧ s (M+n) ≤ r^(M+n)*(s M/r^M) := by
  have p : 0 < r := lt_of_lt_of_le (div_pos (a _ (by omega : M ≤ M+1)) (a M le_rfl))
    (h _ le_rfl)
  have t := p136_l03 (l := 0) (M := M) (s := s) le_rfl p.le
    (fun i k => ⟨by rw [zero_mul]; exact (a _ (by omega)).le,
      (div_le_iff₀ (a i k)).mp (h i k)⟩) n
  refine ⟨p,t.2.trans_eq ?_⟩
  rw [pow_add]; field_simp

theorem p136_l43 (a : ∀ i ≥ M, 0 < s i) (h : ∀ i ≥ M, ratio s i ≤ r)
    (q : r < 1) {n : ℕ} (u : 0 < n) :
    0 < pref s (M+n)-pref s M ∧ pref s (M+n)-pref s M < s M/(1-r) := by
  have v := (p136_l08 a h n).1
  have k := p136_l03 (s := s) (M := M) (l := 0) le_rfl v.le
    (fun i l => ⟨by rw [zero_mul]; exact (a _ (by omega)).le,
      (div_le_iff₀ (a i l)).mp (h i l)⟩)
  rw [p132_l03,add_sub_cancel_left]
  constructor
  · exact sum_pos (fun i _ => a _ (Nat.le_add_right M i)) ⟨0,mem_range.mpr u⟩
  · apply lt_of_le_of_lt (prefLe (s := tail s M) (t := fun i => s M*r^i) (fun i => (k i).2) n)
    rw [proposition_3_3_8_corrected _ q.ne]
    apply div_lt_div_of_pos_right _ (sub_pos.mpr q)
    nlinarith [mul_pos (a M le_rfl) (pow_pos v n)]

abbrev StrictGeometricBlock := @p136_l43

theorem corollary_3_3_28 (p : r < 1) (a : ∀ᶠ i in atTop, s i ≠ 0)
    (h : Lim (fun i => |ratio s i|) r) : Absolute s ∧ Conv s := by
  have u := absolute_iff.mpr (summable_of_ratio_test_tendsto_lt_one p a
    (by simpa [Real.norm_eq_abs,ratio,abs_div] using h))
  exact ⟨u,proposition_3_3_27 u⟩
theorem corollary_3_3_24 (a : ∀ᶠ i in atTop, 0 < s i) (h : Lim (ratio s) r) :
    (r < 1 → Conv s) ∧ (1 < r → Tendsto (pref s) atTop atTop) := by
  have v : ∀ᶠ i in atTop, 0 < ratio s i := by
    filter_upwards [a,(tendsto_add_atTop_nat 1).eventually a]
      with i p q using div_pos q p
  have k : Lim (fun i => |ratio s i|) r := h.congr' (v.mono fun i t => (abs_of_pos t).symm)
  refine ⟨fun p => (corollary_3_3_28 p (a.mono fun _ t => t.ne') k).2,fun p => ?_⟩
  exact escapeOfPositive (a.mono fun i t => t.le) (corollary_3_3_14 fun w =>
    not_tendsto_atTop_of_tendsto_nhds w.abs (exercise_3_1_13_b_corrected k p))

theorem p137_l49 : Lim (ratio harm) 1 ∧ Lim (ratio (ps 2)) 1 ∧ ¬Conv harm ∧ Conv (ps 2) := by
  have h : Lim (ratio harm) 1 := by
    have t := ((tendsto_add_atTop_iff_nat 1).mpr p133_l119.1).const_sub 1
    rw [sub_zero] at t
    apply t.congr; intro i; unfold ratio harm; push_cast; field_simp; ring
  refine ⟨h,?_,p133_l119.2,remark_3_3_20.2⟩
  have t := h.pow 2; rw [one_pow] at t
  apply t.congr; intro i; simp [ratio,ps,harm,Real.rpow_two,div_pow,mul_pow,inv_pow]

theorem proposition_3_3_25 (a : ∀ i ≥ M, 0 < s i) (b : ∀ i ≥ M, 0 < t i)
    (h : ∀ i ≥ M, ratio s i ≤ ratio t i) (u : Conv t) : Conv s := by
  obtain ⟨x,k⟩ := u
  have d (i : ℕ) (p : M ≤ i) : s i/t i ≤ s M/t M := by
    induction i,p using Nat.le_induction with
    | base => exact le_rfl
    | succ i l ih =>
      apply le_trans _ ih
      rw [div_le_div_iff₀ (b _ (by omega)) (b i l)]
      have v := (div_le_div_iff₀ (a i l) (b i l)).mp (h i l)
      rwa [mul_comm (s i)]
  apply theorem_3_3_17_1 _ ⟨_,SumTo.scale k (s M/t M)⟩
  filter_upwards [eventually_ge_atTop M] with i p
  rw [abs_of_pos (a i p)]
  exact (div_le_iff₀ (b i p)).mp (d i p)

def nth (s : SeqR) (i : ℕ) := |s i| ^ ((i:ℝ)⁻¹)
theorem proposition_3_3_30 (h : Lim (nth s) r) :
    (r < 1 → Absolute s) ∧ (1 < r → Tendsto (fun i => |s i|) atTop atTop ∧ ¬Conv s) := by
  have eq (i : ℕ) (u : 0 < i) : nth s i ^ i = |s i| :=
    Real.rpow_inv_natCast_pow (abs_nonneg _) u.ne'
  constructor
  · intro q
    obtain ⟨c,v,w⟩ := exists_between q
    have p : 0 ≤ r := ge_of_tendsto h (Eventually.of_forall fun i => by unfold nth; positivity)
    have k := corollary_3_3_9 1 (show |c| < 1 by rwa [abs_of_nonneg (p.trans v.le)])
    apply theorem_3_3_17_1 _ ⟨_,k⟩
    filter_upwards [h.eventually_le_const v,eventually_gt_atTop 0] with i l t
    rw [abs_abs,one_mul,← eq i t]
    exact pow_le_pow_left₀ (by unfold nth; positivity) l _
  · intro q
    obtain ⟨c,v,w⟩ := exists_between q
    have u : Tendsto (fun i => |s i|) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_pow_atTop_atTop_of_one_lt v)
      filter_upwards [h.eventually_const_le w,eventually_gt_atTop 0] with i l t
      rw [← eq i t]; exact pow_le_pow_left₀ (by linarith) l _
    exact ⟨u,corollary_3_3_14 fun k => not_tendsto_atTop_of_tendsto_nhds k.abs u⟩

theorem p138_l58 : Lim (nth harm) 1 ∧ Lim (nth (ps 2)) 1 ∧ ¬Conv harm ∧ Conv (ps 2) := by
  have w : Lim (fun i => ((i:ℝ)+1)^((i:ℝ)⁻¹)) 1 := by
    let P : Polynomial ℝ := Polynomial.X + Polynomial.C 1
    have ev (n : ℕ) : P.eval (n:ℝ) = (n:ℝ)+1 := by
      unfold P
      rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    have hp : 0 < P.leadingCoeff := by unfold P; rw [Polynomial.leadingCoeff_X_add_C]; exact one_pos
    simpa only [ev,one_div] using corollary_3_2_18 P hp
  have v := w.inv₀ one_ne_zero
  rw [inv_one] at v
  have t : Lim (nth harm) 1 := v.congr fun i => by
    rw [nth,abs_of_pos (by unfold harm; positivity : 0 < harm i),harm,one_div,
      Real.inv_rpow (by positivity)]
  refine ⟨t,?_,p133_l119.2,remark_3_3_20.2⟩
  have k := t.pow 2
  rw [one_pow] at k
  apply k.congr
  intro i
  have u : ps 2 i = harm i * harm i := by simp [ps,harm,rpow_two,sq,div_mul_div_comm]
  rw [nth,nth,u,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),sq]

theorem p138_l57_counterexample :
    Lim (nth (fun i => (-2:ℝ)^i)) 2 ∧ ¬Escapes (fun i => (-2:ℝ)^i) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with i p
    rw [nth,abs_pow,Real.pow_rpow_inv_natCast (abs_nonneg _) p.ne']; norm_num
  · have f (n : ℕ) : pref (fun i => (-2:ℝ)^i) n = (1-(-2:ℝ)^n)/3 := by
      convert proposition_3_3_8_corrected 1 (by norm_num : (-2:ℝ) ≠ 1) n using 1 <;> norm_num
    apply (bothSides (s := pref (fun i => (-2:ℝ)^i)) _ _).2
    · intro n; refine ⟨2*n,by omega,?_⟩
      rw [f,pow_mul]; have t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n); norm_num at *; linarith
    · intro n; refine ⟨2*n+1,by omega,?_⟩
      rw [f,pow_succ,pow_mul]; have t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n); norm_num at *; linarith

def logTerm (x : ℝ) (i : ℕ) := x^(i+1)/((i:ℝ)+1)
theorem p136_l82_corrected (p : |x| < 1) : SumTo (logTerm x) (-log (1-x)) :=
  ofSum (Real.hasSum_pow_div_log_of_abs_lt_one p)
theorem p136_l82_counterexample : ¬(0:ℝ) ≠ 0 ∧ (0:ℝ)^1/1 = 0 := by norm_num
theorem p136_l95 (p : 0 ≤ x) (N i : ℕ) (u : N ≤ i+1) :
    ((N:ℝ)/(N+1)*x)*logTerm x i ≤ logTerm x (i+1) ∧
    logTerm x (i+1) ≤ x*logTerm x i := by
  have v : (N:ℝ) ≤ i+1 := by exact_mod_cast u
  unfold logTerm; rw [pow_succ _ (i+1)]; push_cast
  have z := mul_nonneg (sub_nonneg.mpr v) (mul_nonneg (pow_nonneg p (i+1)) p)
  constructor <;> field_simp <;> nlinarith [mul_nonneg (pow_nonneg p (i+1)) p]

lemma log4bounds (N : ℕ) :
    let a := logTerm (3/4)
    let r := ((N:ℝ)+1)/(N+1+1)*(3/4)
    a N/(1-r) ≤ log 4-pref a N ∧ log 4-pref a N ≤ a N/(1-3/4) := by
  intro a r
  have u : r ≤ 3/4 := by unfold r; field_simp; linarith
  obtain ⟨S,k,b⟩ := theorem_3_3_22 (by unfold r; positivity) u (by norm_num)
    (show 0 ≤ a N by unfold a logTerm; positivity)
    (fun i l => by simpa [r,a] using p136_l95 (by norm_num : (0:ℝ) ≤ 3/4) (N+1) i (by omega))
  have t := tendsto_nhds_unique k (p136_l82_corrected (by norm_num : |(3/4:ℝ)| < 1))
  rw [show (1:ℝ)-3/4 = (4:ℝ)⁻¹ by norm_num,log_inv,neg_neg] at t
  rwa [t] at b

theorem example_3_3_23 : let E := log 4-pref (logTerm (3/4)) 20;
    7/2*(3/4)^21/21 ≤ E ∧ E ≤ 4*(3/4)^21/21 ∧
    0.000396 ≤ E ∧ E ≤ 0.000453 ∧ |E-0.000403| < 0.0000005 := by
  intro E
  have t := log4bounds 20
  have u := log4bounds 40
  norm_num [pref,logTerm,sum_range_succ] at t u
  unfold E
  norm_num [pref,logTerm,sum_range_succ,abs_lt]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

abbrev SuccessiveRatio := @ratio
abbrev ProductOfRatios := @p135_l38
abbrev GeometricTail := @proposition_3_3_21
abbrev MissingRatio := @p135_l79_counterexample
abbrev GeometricSandwich := @p136_l03
abbrev NormalizePositiveRatios := @p136_l08
abbrev OverlongBlock := @p136_l29_counterexample
abbrev CountedBlock := @p136_l29_corrected
abbrev TwoSidedTruncation := @theorem_3_3_22
abbrev UndefinedFirstDivision := @p136_l82_counterexample
abbrev LogarithmicSeries := @p136_l82_corrected
abbrev LogMultipliers := @p136_l95
abbrev EstimateLogFour := @example_3_3_23
abbrev RatioTest := @corollary_3_3_24
abbrev UnitRatioAmbiguity := @p137_l49
abbrev RatioComparison := @proposition_3_3_25
abbrev AbsoluteRatioTest := @corollary_3_3_28
abbrev RootTest := @proposition_3_3_30
abbrev OscillatingGeometric := @p138_l57_counterexample
abbrev UnitRootAmbiguity := @p138_l58

end
end Bridger.RealAnalysisConstructive.Chapter03
