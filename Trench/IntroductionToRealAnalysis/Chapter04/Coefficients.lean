import Trench.IntroductionToRealAnalysis.Chapter04.Binomial

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open PowerSums (RepresentsOn zeroSeries absoluteInterior LongDivision divisionStep exponential sine cosine
  quadratic exponentialSeries sineSeries cosineSeries quadraticSeries)
open scoped Topology

def row (c : ℕ → ℝ) (n : ℕ) := (List.range n).map c
def unitCoeff := quadratic 1 0 0
def alternatingExp (n : ℕ) := (-1:ℝ)^n*exponential n
def sineOver (n : ℕ) := sine (n+1)
def logOne (n : ℕ) := if n = 0 then (0:ℝ) else (-1:ℝ)^(n-1)/n
def expPlus (n : ℕ) := unitCoeff n + exponential n
def reciprocalEven (k n : ℕ) : ℝ := if n%k = 0 then (-1:ℝ)^(n/k) else 0

lemma reciprocalExpansion {k : ℕ} (p : 0 < k) :
    RepresentsOn (reciprocalEven k) 0 (fun x => 1/(1+x^k)) (Ioo (-1) 1) := by
  refine zeroSeries.mpr fun x hx => ?_
  have d : StrictMono (fun n => k*n) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h p
  have t := p109_l17.2 (-x^k) (by
    rw [abs_neg,abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr hx) p.ne')
  rw [sub_neg_eq_add] at t
  refine (exercise_4_3_3_b (a := fun n => (-x^k)^n) d ?_ ?_ _).mp t
  · intro n
    simp [reciprocalEven,Nat.mul_div_cancel_left _ p,pow_mul,neg_pow (x^k)]
  intro n hn
  have e : n%k ≠ 0 := fun h => hn (by
    obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero h
    exact ⟨i,hi.symm⟩)
  simp [reciprocalEven,e]

lemma logExpansion : RepresentsOn logOne 0 (fun x => log (1+x)) (Ioo (-1) 1) := by
  refine zeroSeries.mpr fun x hx => ?_
  have t : OrderedSum (Tail (Power logOne x) 1) (log (1+x)) := by
    convert! p285_l14 (abs_lt.mpr hx) using 1
    funext n; simp [Tail,definition_2_1_14,Power,p106_l65,logOne,idx,div_mul_eq_mul_div₀]
  change OrderedSum (Power logOne x) (log (1+x))
  simpa [prefixSum,Power,p106_l65,logOne] using! (p089_l24 1).mp t

lemma productExpansion {u v : ℕ → ℝ} {f g : ℝ → ℝ} {r : ℝ}
    (h : RepresentsOn u 0 f (Ioo (-r) r)) (k : RepresentsOn v 0 g (Ioo (-r) r)) :
    RepresentsOn (Convolution u v) 0 (fun x => f x*g x) (Ioo (-r) r) := by
  have inner {w : ℕ → ℝ} {b : ℝ → ℝ}
      (t : RepresentsOn w 0 b (Ioo (-r) r)) : inside w r := by
    intro x hx
    have a := absoluteInterior t (abs_lt.mp hx)
    exact absoluteBridge.mpr (Summable.of_abs a)
  intro x hx
  have e : |x-0| < r := by simpa using abs_lt.mpr hx
  have m := (theorem_4_5_11 (inner h) (inner k) e).2
  rw [theorem_4_3_2 (p240_l142 (inner h) e).2 (h x hx),
    theorem_4_3_2 (p240_l142 (inner k) e).2 (k x hx)] at m
  exact m

lemma unitExpansion : RepresentsOn unitCoeff 0 (fun _ => 1) (Ioo (-1) 1) := by
  simpa [unitCoeff] using quadraticSeries 1 0 0 (Ioo (-1) 1)

lemma sincExpansion : RepresentsOn sineOver 0 sinc (Ioo (-1) 1) := by
  refine zeroSeries.mpr fun x hx => ?_
  by_cases ex : x = 0
  · subst x; change OrderedSum (Power sineOver 0) (sinc 0); simpa [sineOver,sine,Power,p106_l65] using! (p106_l73 sineOver).2
  have t : OrderedSum (Tail (Power sine x) 1) (sin x) := by
    rw [p089_l24]
    have e : OrderedSum (Power sine x) (sin x) := zeroSeries.mp (sineSeries univ) x (mem_univ x)
    simpa [Power,p106_l65,prefixSum,sine] using e
  change OrderedSum (fun k => sineOver k*x^k) (sinc x)
  convert! scaleOrdered x⁻¹ t using 1
  · ext n; simp only [Tail,definition_2_1_14,Power,p106_l65,sineOver,pow_succ]
    field_simp
  · rw [sinc_of_ne_zero ex,div_eq_inv_mul]

lemma localQuotient {u v : ℕ → ℝ} {f g : ℝ → ℝ}
    (h : RepresentsOn u 0 f (Ioo (-1) 1)) (k : RepresentsOn v 0 g (Ioo (-1) 1))
    (e : v 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ RepresentsOn (LongDivision u v) 0 (fun x => f x/g x) (Ioo (-δ) δ) := by
  obtain ⟨δ,p,_,_,t⟩ := PowerSums.quotient one_pos h k e
  exact ⟨δ,p,t⟩

lemma rowFour (c : ℕ → ℝ) : row c 4 = [c 0,c 1,c 2,c 3] := rfl
lemma rowSix (c : ℕ → ℝ) : row c 6 = [c 0,c 1,c 2,c 3,c 4,c 5] := rfl
lemma rowSeven (c : ℕ → ℝ) : row c 7 = [c 0,c 1,c 2,c 3,c 4,c 5,c 6] := rfl

lemma quotientFour (a b : ℕ → ℝ) (e : b 0 ≠ 0) (s t u v : ℝ)
    (p : s*b 0 = a 0) (q : t*b 0+s*b 1 = a 1)
    (h : u*b 0+s*b 2+t*b 1 = a 2) (k : v*b 0+s*b 3+t*b 2+u*b 1 = a 3) :
    row (LongDivision a b) 4 = [s,t,u,v] := by
  have w := divisionStep a b
  have z : LongDivision a b 0 = s := by rw [w 0,div_eq_iff e]; simp [p]
  have l : LongDivision a b 1 = t := by
    rw [w 1,div_eq_iff e]; norm_num [z]; linarith
  have m : LongDivision a b 2 = u := by
    rw [w 2,div_eq_iff e]; norm_num [Finset.sum_range_succ,z,l]; linarith
  have n : LongDivision a b 3 = v := by
    rw [w 3,div_eq_iff e]; norm_num [Finset.sum_range_succ,z,l,m]; linarith
  rw [rowFour,z,l,m,n]
lemma evenInverse (b : ℕ → ℝ) (p : b 0 = 1) (q : b 1 = 0) (h : b 3 = 0) (k : b 5 = 0) :
    row (LongDivision unitCoeff b) 7 =
      [1,0,-b 2,0,b 2^2-b 4,0,-b 6+2*b 2*b 4-b 2^3] := by
  let c := LongDivision unitCoeff b
  have t (n : ℕ) : c n = unitCoeff n - ∑ j ∈ Finset.range n, c j*b (n-j) := by
    simpa only [c,p,div_one] using divisionStep unitCoeff b n
  have c0 : c 0 = 1 := by rw [t 0]; norm_num [unitCoeff,quadratic]
  have c1 : c 1 = 0 := by rw [t 1]; norm_num [unitCoeff,quadratic,c0,q]
  have c2 : c 2 = -b 2 := by rw [t 2]; norm_num [unitCoeff,quadratic,Finset.sum_range_succ,c0,c1]
  have c3 : c 3 = 0 := by rw [t 3]; norm_num [unitCoeff,quadratic,Finset.sum_range_succ,c0,c1,c2,q,h]
  have c4 : c 4 = b 2^2-b 4 := by
    rw [t 4]; norm_num [unitCoeff,quadratic,Finset.sum_range_succ,c0,c1,c2,c3]; ring
  have c5 : c 5 = 0 := by
    rw [t 5]; norm_num [unitCoeff,quadratic,Finset.sum_range_succ,c0,c1,c2,c3,c4,q,h,k]
  change row c 7 = _
  rw [rowSeven,t 6]
  norm_num [unitCoeff,quadratic,Finset.sum_range_succ,c0,c1,c2,c3,c4,c5]
  ring

-- @281:7-85 ReciprocalExponentialPlusOne
theorem example_4_5_14 :
    (∃ δ : ℝ, 0 < δ ∧ RepresentsOn (LongDivision unitCoeff expPlus) 0
      (fun x => 1/(1+exp x)) (Ioo (-δ) δ)) ∧
    row (LongDivision unitCoeff expPlus) 4 = [1/2,-1/4,0,1/48] := by
  have h : RepresentsOn expPlus 0 (fun x => 1+exp x) (Ioo (-1) 1) := by
    refine zeroSeries.mpr fun x hx => ?_
    simpa [expPlus,add_mul] using! addOrdered (zeroSeries.mp unitExpansion x hx)
      (zeroSeries.mp (exponentialSeries univ) x (mem_univ x))
  refine ⟨localQuotient unitExpansion h (by norm_num [expPlus,unitCoeff,quadratic,exponential]),?_⟩
  apply quotientFour <;> norm_num [unitCoeff,quadratic,expPlus,exponential,Nat.factorial]
-- @288:56-58 ExponentialSineFirstFour
theorem exercise_4_5_24_a :
    (∀ r : ℝ, RepresentsOn (Convolution exponential sine) 0 (fun x => exp x*sin x) (Ioo (-r) r)) ∧
    row (Convolution exponential sine) 6 = [0,1,1,1/3,0,-1/30] := by
  refine ⟨fun r => productExpansion (exponentialSeries _) (sineSeries _),?_⟩
  rw [rowSix]
  norm_num [Convolution,p104_l38,Finset.sum_range_succ,exponential,sine,Nat.factorial]
-- @567:26-28 ExponentialSineFifthCoefficientRefuted
theorem answer_4_5_24_a_counterexample : Convolution exponential sine 5 ≠ -3/40 := by
  norm_num [Convolution,p104_l38,Finset.sum_range_succ,exponential,sine,Nat.factorial]
-- @288:59-61 NegativeExponentialQuadratic
theorem exercise_4_5_24_b :
    RepresentsOn (Convolution alternatingExp (reciprocalEven 2)) 0
      (fun x => exp (-x)/(1+x^2)) (Ioo (-1) 1) ∧
    row (Convolution alternatingExp (reciprocalEven 2)) 4 =
      [1,-1,-1/2,5/6] := by
  have h : RepresentsOn alternatingExp 0 (fun x => exp (-x)) (Ioo (-1) 1) := by
    refine zeroSeries.mpr fun x _ => ?_
    simpa [alternatingExp,neg_pow x,mul_comm,mul_left_comm,mul_assoc] using
      zeroSeries.mp (exponentialSeries univ) (-x) (mem_univ _)
  refine ⟨by simpa only [mul_one_div] using
    productExpansion h (reciprocalExpansion (by decide : 0 < 2)),?_⟩
  rw [rowFour]
  norm_num [Convolution,p104_l38,Finset.sum_range_succ,reciprocalEven,alternatingExp,exponential,Nat.factorial]
-- @288:62-63 CosineSixthPowerDenominator
theorem exercise_4_5_24_c :
    RepresentsOn (Convolution cosine (reciprocalEven 6)) 0
      (fun x => cos x/(1+x^6)) (Ioo (-1) 1) ∧
    row (Convolution cosine (reciprocalEven 6)) 7 =
      [1,0,-1/2,0,1/24,0,-721/720] := by
  refine ⟨by simpa only [mul_one_div] using
    productExpansion (cosineSeries _) (reciprocalExpansion (by decide : 0 < 6)),?_⟩
  rw [rowSeven]
  norm_num [Convolution,p104_l38,Finset.sum_range_succ,reciprocalEven,cosine,Nat.factorial]
-- @288:64-64 SineTimesLogarithm
theorem exercise_4_5_24_d :
    RepresentsOn (Convolution sine logOne) 0 (fun x => sin x*log (1+x)) (Ioo (-1) 1) ∧
    row (Convolution sine logOne) 6 = [0,0,1,-1/2,1/6,-1/6] := by
  refine ⟨productExpansion (sineSeries _) logExpansion,?_⟩
  rw [rowSix]
  norm_num [Convolution,p104_l38,Finset.sum_range_succ,sine,logOne,Nat.factorial]

lemma sincRemoval (f : ℝ → ℝ) (h : ContinuousAt f 0) :
    ContinuousAt (fun x => f x / sinc x) 0 ∧
    (fun x => f x / sinc x) 0 = f 0 ∧
    ∀ x : ℝ, x ≠ 0 → f x/sinc x = x*f x/sin x := by
  refine ⟨h.div continuous_sinc.continuousAt (by simp),by simp,fun x hx => ?_⟩
  rw [sinc_of_ne_zero hx,div_div_eq_mul_div,mul_comm]
-- @289:13-17 ExponentialOverSinc
theorem exercise_4_5_27_a :
    ContinuousAt (fun x => exp x/sinc x) 0 ∧ exp 0/sinc 0 = 1 ∧
    (∀ x : ℝ, x ≠ 0 → exp x/sinc x = x*exp x/sin x) ∧
    (∃ δ : ℝ, 0 < δ ∧ RepresentsOn (LongDivision exponential sineOver) 0
      (fun x => exp x/sinc x) (Ioo (-δ) δ)) ∧
    row (LongDivision exponential sineOver) 4 = [1,1,2/3,1/3] := by
  have h := sincRemoval exp continuous_exp.continuousAt
  refine ⟨h.1,by simp,h.2.2,localQuotient (exponentialSeries _) sincExpansion
    (by norm_num [sineOver,sine]),?_⟩
  apply quotientFour <;> norm_num [sineOver,sine,exponential,Nat.factorial]
-- @289:18-20 CosineCyclotomicDivision
theorem exercise_4_5_27_b :
    (∃ δ : ℝ, 0 < δ ∧ RepresentsOn (LongDivision cosine (quadratic 1 1 1)) 0
      (fun x => cos x/(1+x+x^2)) (Ioo (-δ) δ)) ∧
    row (LongDivision cosine (quadratic 1 1 1)) 4 = [1,-1,-1/2,3/2] := by
  refine ⟨by simpa only [one_mul] using localQuotient (cosineSeries _) (quadraticSeries 1 1 1 _) (by norm_num [quadratic]),?_⟩
  apply quotientFour <;> norm_num [cosine,quadratic,Nat.factorial]
-- @289:21-21 SecantCoefficients
theorem exercise_4_5_27_c :
    (∃ δ : ℝ, 0 < δ ∧ RepresentsOn (LongDivision unitCoeff cosine) 0
      (fun x => 1/cos x) (Ioo (-δ) δ)) ∧
    row (LongDivision unitCoeff cosine) 7 = [1,0,1/2,0,5/24,0,61/720] := by
  refine ⟨localQuotient unitExpansion (cosineSeries _) (by norm_num [cosine]),?_⟩
  rw [evenInverse] <;> norm_num [cosine,Nat.factorial]
-- @289:22-22 ReciprocalSincCoefficients
theorem exercise_4_5_27_d :
    ContinuousAt (fun x => 1/sinc x) 0 ∧ 1/sinc 0 = 1 ∧
    (∀ x : ℝ, x ≠ 0 → 1/sinc x = x/sin x) ∧
    (∃ δ : ℝ, 0 < δ ∧ RepresentsOn (LongDivision unitCoeff sineOver) 0
      (fun x => 1/sinc x) (Ioo (-δ) δ)) ∧
    row (LongDivision unitCoeff sineOver) 7 = [1,0,1/6,0,7/360,0,31/15120] := by
  have h := sincRemoval (fun _ => 1) continuousAt_const
  refine ⟨h.1,by simp,by simpa using h.2.2,localQuotient unitExpansion sincExpansion
    (by norm_num [sineOver,sine]),?_⟩
  rw [evenInverse] <;> norm_num [sineOver,sine,Nat.factorial]
-- @289:23-24 RemovableDoubleAngleQuotient
theorem exercise_4_5_27_e :
    (∀ x : ℝ, sin x ≠ 0 → sin (2*x)/sin x = 2*cos x) ∧
    Continuous (fun x => 2*cos x) ∧
    RepresentsOn (fun n => 2*cosine n) 0 (fun x => 2*cos x) univ ∧
    row (fun n => 2*cosine n) 7 = [2,0,-1,0,1/12,0,-1/360] := by
  refine ⟨PowerSums.doubleSine.2.2.2.1,by fun_prop,PowerSums.doubleSine.2.2.1,?_⟩
  rw [rowSeven]; norm_num [cosine,Nat.factorial]

def recur (u : ℕ → ℝ) := u 0 = 5 ∧ u 1 = 5 ∧ ∀ n, u (n+2) = u (n+1)-6*u n
-- @289:25-29 RecurrenceGeneratingFunction
theorem exercise_4_5_28_a {u : ℕ → ℝ} {x a : ℝ} (h : recur u)
    (t : OrderedSum (Power u x) a) : a = 5/(1-x+6*x^2) := by
  have d : 0 < 1-x+6*x^2 := by nlinarith [sq_nonneg (12*x-1)]
  have k : OrderedSum (Tail (Power u x) 1) (a-5) := by
    rw [p089_l24]; simpa [Power,p106_l65,prefixSum,h.1] using t
  have m : OrderedSum (Tail (Power u x) 2) (a-(5+5*x)) := by
    rw [p089_l24]; simpa [Power,p106_l65,prefixSum,h.1,h.2.1,Finset.sum_range_succ] using t
  have j := (theorem_4_3_3 (scaleOrdered x k) (scaleOrdered (6*x^2) t) 1).2.2
  have e : a-(5+5*x) = x*(a-5)-6*x^2*a := by
    apply theorem_4_3_2 m
    convert j using 1
    ext n; simp only [Tail,definition_2_1_14,Power,p106_l65,h.2.2,Pi.sub_apply,pow_add]; ring
  rw [eq_div_iff d.ne']; linarith
-- @567:59-69 WrongRecurrenceAtSecondDegree
theorem answer_4_5_28_counterexample :
    ¬recur (fun n => (3:ℝ)^(n+1)-(-2:ℝ)^(n+1)) := by
  intro h; have e := h.2.2 0; norm_num at e
-- @289:30-32 ConjugateGeometricCoefficients
theorem exercise_4_5_28_b {u : ℕ → ℝ} (h : recur u) :
    let z : ℂ := (1+Complex.I*Real.sqrt 23)/2
    let w : ℂ := (1-Complex.I*Real.sqrt 23)/2
    z ≠ w ∧ ∀ n, (u n:ℂ) = 5*(z^(n+1)-w^(n+1))/(z-w) := by
  intro z w
  have q : ((√23:ℝ):ℂ)^2 = 23 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 23)
  have d : z-w ≠ 0 := by
    rw [show z-w = Complex.I*√23 by unfold z w; ring]
    exact mul_ne_zero Complex.I_ne_zero (by intro k; rw [k] at q; norm_num at q)
  have e : z+w = 1 := by unfold z w; ring
  have l : z*w = 6 := by
    unfold z w
    rw [show (1+Complex.I*√23)/2*((1-Complex.I*√23)/2) =
      (1-Complex.I^2*((√23:ℝ):ℂ)^2)/4 by ring,q,Complex.I_sq]
    norm_num
  refine ⟨sub_ne_zero.mp d,fun n => ?_⟩
  rw [eq_div_iff d]
  induction n using Nat.twoStepInduction with
  | zero => simp [h.1]
  | one =>
    rw [h.2.1]; push_cast
    change (5:ℂ)*(z-w) = 5*(z^2-w^2)
    linear_combination -5*(z-w)*e
  | more n ih j =>
    rw [h.2.2]; push_cast
    rw [sub_mul,mul_assoc,j,ih]
    simp only [pow_succ]
    linear_combination -5*(z^n*z^2-w^n*w^2)*e + 5*(z^n*z-w^n*w)*l

-- @289:31-32 ConjugateDifferenceOfGeometricSeries
theorem p289_l31 {u : ℕ → ℝ} (h : recur u) (x : ℝ) :
    let z : ℂ := (1+Complex.I*Real.sqrt 23)/2
    let w : ℂ := (1-Complex.I*Real.sqrt 23)/2
    ‖z*x‖ < 1 → ‖w*x‖ < 1 →
    HasSum (fun n => (Power u x n:ℂ))
      (5*z/(z-w)*(1-z*x)⁻¹ - 5*w/(z-w)*(1-w*x)⁻¹) ∧
    OrderedSum (Power u x) (5/(1-x+6*x^2)) := by
  intro z w p q
  have e (n : ℕ) : (Power u x n:ℂ) =
      5*z/(z-w)*(z*x)^n - 5*w/(z-w)*(w*x)^n := by
    rw [Power,p106_l65,Complex.ofReal_mul,Complex.ofReal_pow,(exercise_4_5_28_b h).2 n]
    change 5*(z^(n+1)-w^(n+1))/(z-w)*(x:ℂ)^n = _
    rw [mul_pow,mul_pow,pow_succ,pow_succ]; ring
  have t : HasSum (fun n => (Power u x n:ℂ))
      (5*z/(z-w)*(1-z*x)⁻¹ - 5*w/(z-w)*(1-w*x)⁻¹) := by
    simp_rw [e]
    exact ((hasSum_geometric_of_norm_lt_one p).mul_left _).sub
      ((hasSum_geometric_of_norm_lt_one q).mul_left _)
  refine ⟨t,?_⟩
  have s := Complex.continuous_re.continuousAt.tendsto.comp t.tendsto_sum_nat
  simp only [Function.comp_def,Complex.re_sum,Complex.ofReal_re] at s
  have v := exercise_4_5_28_a (x := x) h s
  rw [← v]
  exact s

abbrev ReciprocalExponentialPlusOne := @example_4_5_14 -- 281:7-85
abbrev ExponentialSineFirstFour := @exercise_4_5_24_a -- 288:56-58
abbrev ExponentialSineFifthCoefficientRefuted := @answer_4_5_24_a_counterexample -- 567:26-28
abbrev NegativeExponentialQuadratic := @exercise_4_5_24_b -- 288:59-61
abbrev CosineSixthPowerDenominator := @exercise_4_5_24_c -- 288:62-63
abbrev SineTimesLogarithm := @exercise_4_5_24_d -- 288:64-64
abbrev ExponentialOverSinc := @exercise_4_5_27_a -- 289:13-17
abbrev CosineCyclotomicDivision := @exercise_4_5_27_b -- 289:18-20
abbrev SecantCoefficients := @exercise_4_5_27_c -- 289:21-21
abbrev ReciprocalSincCoefficients := @exercise_4_5_27_d -- 289:22-22
abbrev RemovableDoubleAngleQuotient := @exercise_4_5_27_e -- 289:23-24
abbrev RecurrenceGeneratingFunction := @exercise_4_5_28_a -- 289:25-29
abbrev WrongRecurrenceAtSecondDegree := @answer_4_5_28_counterexample -- 567:59-69
abbrev ConjugateGeometricCoefficients := @exercise_4_5_28_b -- 289:30-32
abbrev ConjugateDifferenceOfGeometricSeries := @p289_l31 -- 289:31-32

end Trench.IntroductionToRealAnalysis.Chapter04
