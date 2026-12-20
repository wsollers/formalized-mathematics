import Trench.IntroductionToRealAnalysis.Chapter04.Tests
import Trench.IntroductionToRealAnalysis.Chapter02.Convolution
import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsGauss
import Bruckner.ElementaryRealAnalysis.Chapter03.IntegralRemainders
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {x : ℕ → ℝ} {a b r : ℝ}

def forward (x : ℕ → ℝ) (n : ℕ) := (n : ℝ)*(x (n+1)/x n-1)

lemma positiveEscape (p : ∀ᶠ n in atTop, 0 < x n) (h : ¬seriesConv x) :
    Tendsto (prefixSum x) atTop atTop := p216_l06 (p.mono fun _ ht => ht.le) h

-- @216:44-46 IndexTimesGeometricEscapes
theorem p216_l44 (h : 1 ≤ r) :
    Tendsto (prefixSum (fun n => (n:ℝ)*r^n)) atTop atTop :=
  p216_l06 (Eventually.of_forall fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans h) _)) (example_4_3_6 h)

-- @223:4-8 ReciprocalPowerTangentBound
theorem p223_l04 (p : 0 < a) (q : 0 < b) : 1-a*b < 1/(1+b)^a := by
  have t : log (1+b) < b := by
    simpa using log_lt_sub_one_of_pos (by positivity : 0 < 1+b) (by linarith)
  rw [rpow_def_of_pos (by positivity : 0 < 1+b),one_div,← exp_neg]
  exact lt_of_lt_of_le (by nlinarith [mul_lt_mul_of_pos_left t p]) (add_one_le_exp _)

-- @223:9-15 ReciprocalPowerSecondOrderRemainder
theorem p223_l09 (p : 0 < a) (q : 0 < b) :
    ∃ c ∈ Ioo 0 b, 1/(1+b)^a = 1-a*b + a*(a+1)/(2*(1+c)^(a+2))*b^2 := by
  let f := fun x : ℝ => (1+x)^(-a)
  let d := fun x : ℝ => -a*(1+x)^(-a-1)
  let g := fun x : ℝ => f x+(b-x)*d x
  let r := fun x : ℝ => a*(a+1)/(1+x)^(a+2)
  have t (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g ((b-x)*r x) x := by
    have v : 0 < 1+x := by positivity
    have k := (hasDerivAt_id' x).const_add (1:ℝ)
    have u : HasDerivAt f (d x) x := by
      simpa [f,d] using k.rpow_const (p := -a) (.inl v.ne')
    have w : HasDerivAt d (r x) x := by
      refine ((k.rpow_const (p := -a-1) (.inl v.ne')).const_mul (-a)).congr_deriv ?_
      rw [show -a-1-1 = -(a+2) by ring,rpow_neg v.le]
      unfold r; ring
    exact (u.add (((hasDerivAt_id' x).const_sub b).mul w)).congr_deriv (by ring)
  have m (x : ℝ) : HasDerivAt (fun y => (b-y)^2) (-2*(b-x)) x :=
    (((hasDerivAt_id' x).const_sub b).pow 2).congr_deriv (by norm_num <;> ring)
  obtain ⟨c,hc,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun x => (b-x)*r x) q
    (fun x hx => (t x hx.1).continuousAt.continuousWithinAt) (fun x hx => t x hx.1.le)
    (fun x => (b-x)^2) (fun x => -2*(b-x)) (by fun_prop) (fun x _ => m x)
  have k : g b-g 0 = b^2*r c/2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hc.2.ne' : b-c ≠ 0)
    linear_combination e / 2
  refine ⟨c,hc,?_⟩
  simp [g,d,f,rpow_neg (show 0 ≤ 1+b by positivity)] at k
  rw [show a*(a+1)/(2*(1+c)^(a+2))*b^2 = b^2*r c/2 by unfold r; ring]
  rw [one_div]; linarith

-- @222:36-42 DecreasingHarmonicTermsStillDiverge
theorem p222_l36 : (∀ i, reciprocal (i+1)/reciprocal i < 1) ∧ ¬seriesConv reciprocal := by
  refine ⟨fun i => ?_,example_2_5_11.2⟩
  rw [div_lt_one (one_div_pos.mpr (idxPos _))]
  apply one_div_lt_one_div_of_lt (idxPos _)
  simp [idx]

-- @222:42-48 ForwardRatioTelescopingBound
theorem p222_l42 (p : ∀ᶠ n in atTop, 0 < x n) (d : 0 < a)
    (h : ∀ᶠ n in atTop, forward x n ≤ -1-a) : seriesConv x := by
  obtain ⟨N,q⟩ := eventually_atTop.mp (p.and h)
  have k (i : ℕ) (hi : N ≤ i) :
      a*x i ≤ i*x i - ((i:ℝ)+1)*x (i+1) := by
    obtain ⟨z,w⟩ := q i hi
    unfold forward at w
    field_simp [z] at w
    have v : x (i+1) ≤ x i := by
      by_contra! h'
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h'.le),mul_pos d z]
    nlinarith
  rw [proposition_2_5_6 N]
  apply (theorem_4_3_8 (x := Tail x N) fun i => (q _ (by omega : N ≤ i+N)).1.le).1.mpr
  refine ⟨N*x N/a,?_⟩
  rintro _ ⟨n,rfl⟩
  have u : a*prefixSum (Tail x N) n ≤ N*x N - ↑(n+N)*x (n+N) := by
    induction n with
    | zero => simp [prefixSum]
    | succ n ih =>
      simp only [prefixSum,Finset.sum_range_succ,Tail,definition_2_1_14,
        show n.succ+N = n+N+1 by omega,Nat.cast_add,Nat.cast_one] at ih ⊢
      have w := k (n+N) (by omega)
      push_cast at w
      linarith
  rw [le_div_iff₀ d,mul_comm]
  exact u.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (q _ (by omega)).1.le))

lemma harmonicLower (p : ∀ᶠ n in atTop, 0 < x n)
    (h : ∀ᶠ n in atTop, -1 ≤ forward x n) : ¬seriesConv x := by
  obtain ⟨N,q⟩ := eventually_atTop.mp (p.and (h.and (eventually_gt_atTop 1)))
  let c := ((N:ℝ)-1)*x N
  have d : 0 < c := mul_pos (sub_pos.mpr (by exact_mod_cast (q N le_rfl).2.2)) (q N le_rfl).1
  have e (i) (hi : N ≤ i) : c ≤ ((i:ℝ)-1)*x i := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      obtain ⟨t,w,_⟩ := q i hi
      unfold forward at w
      field_simp [t] at w
      push_cast; linarith
  rintro ⟨s,t⟩
  apply harmonicFails
  apply eventualCompare _ ⟨_,scaleOrdered c⁻¹ t⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  have j : 0 < i := lt_trans (by decide) (q i hi).2.2
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) d]
  exact ⟨by positivity,by nlinarith [e i hi,(q i hi).1]⟩

-- @222:48-53 ForwardRatioHarmonicLowerBound
theorem p222_l48 (p : ∀ᶠ n in atTop, 0 < x n) (q : b < 1)
    (h : ∀ᶠ n in atTop, -b ≤ forward x n) : Tendsto (prefixSum x) atTop atTop :=
  positiveEscape p (harmonicLower p (h.mono fun n hn => by linarith))

-- @222:54-224:13 ForwardRaabeUpperAndLower
theorem theorem_4_3_16 (p : ∀ᶠ n in atTop, 0 < x n) :
    (eHigh (forward x) < -1 → seriesConv x) ∧
    (-1 < eLow (forward x) → Tendsto (prefixSum x) atTop atTop) := by
  constructor
  · intro t
    obtain ⟨c,h,d⟩ := EReal.exists_between_coe_real t
    have z : c < -1 := EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_neg,EReal.coe_one] using d)
    apply p222_l42 p (show 0 < -1-c by linarith)
    filter_upwards [eventually_lt_of_limsup_lt h] with i hi
    linarith [show forward x i < c from EReal.coe_lt_coe_iff.mp hi]
  · intro t
    apply positiveEscape p
    apply harmonicLower p
    filter_upwards [eventually_lt_of_lt_liminf t] with i hi
    exact le_of_lt (EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_neg,EReal.coe_one] using hi) : -1 < forward x i)

-- @222:75-75 ForwardRaabeStraddlingExamples
theorem p222_l75 :
    ∃ u v : ℕ → ℝ, (∀ n, 0 < u n ∧ 0 < v n) ∧ seriesConv u ∧ ¬seriesConv v ∧
      eLow (forward u) ≤ -1 ∧ -1 ≤ eHigh (forward u) ∧
      eLow (forward v) ≤ -1 ∧ -1 ≤ eHigh (forward v) := by
  let v := fun n : ℕ => if n%2 = 0 then (1:ℝ) else 2
  let u := fun n : ℕ => v n*(1/2:ℝ)^n
  have b (n : ℕ) : 1 ≤ v n ∧ v n ≤ 2 := by unfold v; split <;> norm_num
  have p (n) : 0 < v n := one_pos.trans_le (b n).1
  have q (n) : 0 < u n := mul_pos (p n) (by positivity)
  obtain ⟨_,t⟩ := (example_4_3_1 (1/2)).1.mpr (by norm_num)
  have s : seriesConv u := eventualCompare
    (Eventually.of_forall fun n => ⟨(q n).le,mul_le_mul_of_nonneg_right (b n).2 (by positivity)⟩)
    ⟨_,scaleOrdered 2 t⟩
  have k : ¬seriesConv v := fun h => not_le_of_gt one_pos
    (ge_of_tendsto (proposition_2_5_9 h) (Eventually.of_forall fun n => (b n).1))
  refine ⟨u,v,fun n => ⟨q n,p n⟩,s,k,le_of_not_gt ?_,le_of_not_gt ?_,
    le_of_not_gt ?_,le_of_not_gt ?_⟩
  · intro h
    obtain ⟨_,l⟩ := s
    exact not_tendsto_nhds_of_tendsto_atTop
      ((theorem_4_3_16 (Eventually.of_forall q)).2 h) _ l
  · intro h
    obtain ⟨m,e⟩ := (oddsStrict.tendsto_atTop.eventually (eventually_lt_of_limsup_lt h)).exists
    have z : forward u (odds m) = 0 := by
      simp [forward,u,v,odds,pow_succ,show (2*m+1)%2 = 1 by omega,
        show (2*m)%2 = 0 by omega,show (2:ℝ)*((1/2)^ (2*m)*(1/2)) = (1/2)^(2*m) by ring,
        div_self (by positivity : (1/2:ℝ)^(2*m) ≠ 0)]
    norm_num [liftSeq,z] at e
    exact one_pos.not_gt e
  · intro h
    obtain ⟨m,e,hm⟩ := ((evensStrict.tendsto_atTop.eventually (eventually_lt_of_lt_liminf h)).and
      (eventually_ge_atTop 1)).exists
    have w : -1 < forward v (evens m) := EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_neg,EReal.coe_one] using e)
    norm_num [forward,v,evens,show (2*m+1+1)%2 = 0 by omega,
      show (2*m+1)%2 = 1 by omega] at w
    linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  · exact fun h => k ((theorem_4_3_16 (Eventually.of_forall p)).1 h)

lemma raabeLimit (p : ∀ n, 0 < x n) (h : Lim (forward x) r) (q : r ≠ -1) :
    seriesConv x ↔ r < -1 := by
  obtain ⟨u,v⟩ := theorem_4_3_16 (Eventually.of_forall p)
  obtain ⟨a,b⟩ := flat (EReal.tendsto_coe.mpr h)
  rw [a] at u; rw [b] at v
  refine ⟨fun ⟨s,t⟩ => ?_,fun k => u (by simpa using EReal.coe_lt_coe_iff.mpr k)⟩
  by_contra! e
  exact not_tendsto_atTop_of_tendsto_nhds t (v (by simpa using EReal.coe_lt_coe_iff.mpr (e.lt_of_ne (Ne.symm q))))

def rising (a : ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, (a+i)

lemma risingPos (p : 0 < a) (n : ℕ) : 0 < rising a n :=
  Finset.prod_pos fun i _ => by positivity

lemma riseRatio (p : 0 < a) (q : 0 < b) (n : ℕ) :
    (rising a (n+1)/rising b (n+1))/(rising a n/rising b n) = (a+n)/(b+n) := by
  rw [show rising a (n+1) = rising a n*(a+n) from Finset.prod_range_succ _ _,
    show rising b (n+1) = rising b n*(b+n) from Finset.prod_range_succ _ _]
  have ha := risingPos p n
  have hb := risingPos q n
  field_simp

-- @241:56-59 RisingFactorQuotientThreshold
theorem exercise_4_3_19_d (p : 0 < a) (q : 0 < b) :
    seriesConv (fun n => rising a n/rising b n) ↔ a < b-1 := by
  let f := fun n => rising a n/rising b n
  have t (n) : 0 < f n := div_pos (risingPos p n) (risingPos q n)
  have e (n) : forward f n = (0+(n:ℝ))/(b+n)*(a-b) := by
    unfold forward f; rw [riseRatio p q]; field_simp; ring
  by_cases k : a-b = -1
  · apply iff_of_false _ (by linarith)
    apply harmonicLower (Eventually.of_forall t)
    filter_upwards with n
    rw [e,k,mul_neg_one,neg_le_neg_iff,div_le_iff₀ (by positivity)]
    linarith
  rw [raabeLimit t (show Lim (forward f) (a-b) by
    simp_rw [funext e]; simpa using (exercise_4_1_14_a 0 q).mul_const (a-b)) k]
  constructor <;> intro w <;> linarith

lemma risingOne (n) : rising 1 n = n.factorial := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [show rising 1 (n+1) = rising 1 n*(1+n) from Finset.prod_range_succ _ _,
      ih,Nat.factorial_succ]; push_cast; ring

-- @224:14-55 FactorialAgainstRisingProduct
theorem example_4_3_13 (p : 0 < a) :
    seriesConv (fun n => (n.factorial:ℝ)/rising a n) ↔ 2 < a := by
  simpa only [risingOne,show (1:ℝ) < a-1 ↔ 2 < a by constructor <;> intro h <;> linarith]
    using exercise_4_3_19_d zero_lt_one p

-- @226:38-54 AlternatingRisingAbsoluteThreshold
theorem example_4_3_20 (p : 0 < a) :
    absolute (fun n => (-1:ℝ)^n*((n.factorial:ℝ)/rising a n)) ↔ 2 < a := by
  simpa [absolute,abs_mul,abs_pow,abs_div,abs_of_pos (risingPos p _)]
    using example_4_3_13 p

-- @241:42-47 CentralBinomialSeriesDiverges
theorem exercise_4_3_19_a :
    ¬seriesConv (fun n => ((2*n).factorial:ℝ)/(2^(2*n)*(n.factorial:ℝ)^2)) := by
  apply harmonicLower (Eventually.of_forall fun n => by positivity)
  filter_upwards with n
  unfold forward
  dsimp only
  rw [show 2*(n+1) = 2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
    Nat.factorial_succ,pow_succ,pow_succ]
  push_cast; field_simp; nlinarith

-- @241:52-55 OddDenominatorProduct
theorem exercise_4_3_19_c :
    seriesConv (fun n => 2^n*(n.factorial:ℝ)/(∏ i ∈ Finset.range n, (2*(i:ℝ)+5))) := by
  convert (example_4_3_13 (a := 5/2) (by norm_num)).mpr (by norm_num) using 1
  ext n
  have h : (∏ i ∈ Finset.range n, (2*(i:ℝ)+5)) = 2^n*rising (5/2) n := by
    simp_rw [show ∀ i : ℕ, 2*(i:ℝ)+5 = 2*(5/2+i) from fun i => by ring]
    simp [Finset.prod_mul_distrib,rising]
  rw [h]; field_simp [risingPos (by norm_num : (0:ℝ) < 5/2) n]

open Trench.IntroductionToRealAnalysis.Chapter02 in
-- @243:48-71 NormalizedFormalLeibnizRule
theorem exercise_4_3_39 (f g : ℝ → ℝ) (p : ∀ n, p082_l40 n f 0) (q : ∀ n, p082_l40 n g 0) :
    Convolution (jet f 0) (jet g 0) = jet (f*g) 0 :=
  funext fun n => (productJet (p n) (q n)).2.symm

abbrev IndexTimesGeometricEscapes := @p216_l44 -- 216:44-46
abbrev ReciprocalPowerTangentBound := @p223_l04 -- 223:4-8
abbrev ReciprocalPowerSecondOrderRemainder := @p223_l09 -- 223:9-15
abbrev DecreasingHarmonicTermsStillDiverge := @p222_l36 -- 222:36-42
abbrev ForwardRatioTelescopingBound := @p222_l42 -- 222:42-48
abbrev ForwardRatioHarmonicLowerBound := @p222_l48 -- 222:48-53
abbrev ForwardRaabeUpperAndLower := @theorem_4_3_16 -- 222:54-224:13
abbrev ForwardRaabeStraddlingExamples := @p222_l75 -- 222:75-75
abbrev RisingFactorQuotientThreshold := @exercise_4_3_19_d -- 241:56-59
abbrev FactorialAgainstRisingProduct := @example_4_3_13 -- 224:14-55
abbrev AlternatingRisingAbsoluteThreshold := @example_4_3_20 -- 226:38-54
abbrev CentralBinomialSeriesDiverges := @exercise_4_3_19_a -- 241:42-47
abbrev OddDenominatorProduct := @exercise_4_3_19_c -- 241:52-55
abbrev NormalizedFormalLeibnizRule := @exercise_4_3_39 -- 243:48-71

end Trench.IntroductionToRealAnalysis.Chapter04
