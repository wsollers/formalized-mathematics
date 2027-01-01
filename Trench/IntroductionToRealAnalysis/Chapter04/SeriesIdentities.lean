import Trench.IntroductionToRealAnalysis.Chapter04.Sparse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real RealSequences PowerFunctions
open scoped Topology

def logarithmicSlope (n : ℕ) := (-1:ℝ)^n/idx n

lemma logarithmicRadii :
    Radius (Power logarithmicSlope) 1 ∧ Radius (Power (ic logarithmicSlope)) 1 := by
  have h : Radius (Power logarithmicSlope) 1 := by
    have d (n : ℕ) : logarithmicSlope n ≠ 0 :=
      div_ne_zero (pow_ne_zero n (by norm_num)) (idxPos _).ne'
    have t : Lim (ratio logarithmicSlope) 1 := by
      refine nextRatio.congr fun n => ?_
      simp only [ratio,logarithmicSlope,abs_div,abs_pow,abs_neg,abs_one,one_pow,
        abs_of_pos (idxPos _),idx,Nat.cast_succ]
      field_simp; exact abs_of_pos (by positivity)
    simpa using (theorem_4_5_3 (Eventually.of_forall d)).2.2 1 one_pos t
  refine ⟨h,zero_le_one,icInside h.2.1,fun z hz t => ?_⟩
  obtain ⟨x,hx,hy⟩ := exists_between hz
  have g := dcInside (innerOfConv t)
  rw [dcIc] at g
  exact h.2.2 x (by rwa [abs_of_pos (one_pos.trans hx)])
    (absoluteConv (g _ (by rwa [abs_of_pos (one_pos.trans hx)])))

-- @287:93-99 IntegratedLogarithmicSlopeAndUnitRadius
theorem exercise_4_5_16 {x : ℝ} (p : |x-1| < 1) :
    Radius (Power (ic logarithmicSlope)) 1 ∧
    (∀ t : ℝ, |t-1| < 1 → value logarithmicSlope 1 t = if t = 1 then 1 else log t/(t-1)) ∧
    OrderedSum (fun n => (-1:ℝ)^n*(x-1)^(n+1)/idx n^2)
      (Lebl.BasicAnalysis1.Chapter05.area (value logarithmicSlope 1) 1 x) := by
  have h := logarithmicRadii.1.2.1
  refine ⟨logarithmicRadii.2,fun t ht => ?_,?_⟩
  · split
    · subst t; simp [centerValue,logarithmicSlope,idx]
    rename_i e
    rw [eq_div_iff (sub_ne_zero.mpr e),mul_comm]
    have v := p285_l14 ht
    rw [show 1+(t-1) = t by ring] at v
    apply theorem_4_3_2 (scaleOrdered (t-1) (evaluates h ht).2)
    convert v using 1
    ext n; rw [Power,logarithmicSlope,pow_succ]; ring
  have q : (1:ℝ) ∈ Ioo (1-1) (1+1) ∧ x ∈ Ioo (1-1:ℝ) (1+1) := by
    have := abs_lt.mp p; constructor <;> constructor <;> linarith
  have w := p254_l03 ordConnected_Ioo (fun y hy => ((primitiveValue h (a := 1) (x := y)
    (abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)).2.1).hasDerivWithinAt)
    (coreUniform h 1).2 q.1 q.2
  rw [centerValue,show ic logarithmicSlope 0 = 0 from rfl,zero_add] at w
  rw [← w]
  convert (primitiveValue h p).2.2 using 1
  ext n; unfold logarithmicSlope; field_simp <;> ring

def jetsAtZero (f : ℝ → ℝ) (n : ℕ) := iteratedDeriv n f 0/(n.factorial:ℝ)

-- @288:50-52 HyperbolicJetsByDifferentiationAndExponentialLinearity
theorem exercise_4_5_22 (x : ℝ) :
    (∀ n, jetsAtZero cosh n = (1/2:ℝ)/n.factorial + (1/2)*((-1:ℝ)^n/n.factorial) ∧
      jetsAtZero sinh n = (1/2:ℝ)/n.factorial - (1/2)*((-1:ℝ)^n/n.factorial)) ∧
    OrderedSum (Power (jetsAtZero cosh) x) (cosh x) ∧
    OrderedSum (Power (jetsAtZero sinh) x) (sinh x) := by
  have d (n : ℕ) : jetsAtZero cosh n = (1/2:ℝ)/n.factorial + (1/2)*((-1:ℝ)^n/n.factorial) ∧
      jetsAtZero sinh n = (1/2:ℝ)/n.factorial - (1/2)*((-1:ℝ)^n/n.factorial) := by
    rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
    · rw [h,← two_mul]; simp [jetsAtZero,iteratedDeriv_even_cosh,iteratedDeriv_even_sinh,pow_mul]; constructor <;> ring
    rw [h]; simp [jetsAtZero,iteratedDeriv_odd_cosh,iteratedDeriv_odd_sinh,pow_succ,pow_mul]; constructor <;> ring
  let a := fun n : ℕ => 1/(n.factorial:ℝ)
  let b := fun n : ℕ => (-1:ℝ)^n/n.factorial
  have z (t : ℝ) : Power a t = fun n => t^n/n.factorial := by
    ext n; unfold Power a; ring
  have w (t : ℝ) : Power b t = fun n => (-t)^n/n.factorial := by
    ext n; rw [Power,neg_pow]; unfold b; ring
  have h : inside a (|x|+1) := fun t _ => by rw [z]; exact (exponentialSum t).1
  have k : inside b (|x|+1) := fun t _ => by rw [w]; exact (exponentialSum (-t)).1
  have p : |x-0| < |x|+1 := by simp
  have u := (evaluates h p).2
  have v := (evaluates k p).2
  rw [sub_zero,z] at u
  rw [sub_zero,w] at v
  have r (s : ℝ) := theorem_4_5_10 h k p (1/2) s
  simp only [sub_zero,theorem_4_3_2 u (exponentialSum x).2,
    theorem_4_3_2 v (exponentialSum (-x)).2] at r
  refine ⟨d,?_,?_⟩
  · convert r (1/2) using 1
    · congr 1; ext n; rw [(d _).1]; unfold a b; ring
    rw [cosh_eq]; ring
  convert r (-1/2) using 1
  · congr 1; ext n; rw [(d _).2]; unfold a b; ring
  rw [sinh_eq]; ring

lemma oddChoose (n : ℕ) : ∑ i ∈ Finset.range (n+1), (2*n+1).choose (2*i+1) = 2^(2*n) := by
  let f := fun i => (2*n+1).choose i
  have split (m : ℕ) : (∑ i ∈ Finset.range (2*m), f i) =
      (∑ i ∈ Finset.range m, f (2*i)) + ∑ i ∈ Finset.range m, f (2*i+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by omega,Finset.sum_range_succ,
        Finset.sum_range_succ,ih,Finset.sum_range_succ,Finset.sum_range_succ]
      omega
  have e : (∑ i ∈ Finset.range (n+1), f (2*i)) = ∑ i ∈ Finset.range (n+1), f (2*i+1) := by
    rw [← Finset.sum_range_reflect (fun i => f (2*i)) (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show 2*(n+1-1-i) = 2*n+1-(2*i+1) by omega]
    exact Nat.choose_symm (by omega)
  have h := split (n+1)
  rw [e,show 2*(n+1) = 2*n+1+1 by omega,Nat.sum_range_choose,pow_succ] at h
  change (∑ i ∈ Finset.range (n+1), f (2*i+1)) = _
  omega

def trigTerm (j : ℕ) (x : ℝ) (n : ℕ) := (-1:ℝ)^n*x^(2*n+j)/(2*n+j).factorial

lemma doubleProduct (x : ℝ) (n : ℕ) :
    2*Convolution (trigTerm 1 x) (trigTerm 0 x) n = trigTerm 1 (2*x) n := by
  have e : (∑ i ∈ Finset.range (n+1), ((2*n+1).choose (2*i+1):ℝ)) = 2^(2*n) := by
    exact_mod_cast oddChoose n
  have v (i) (hi : i ∈ Finset.range (n+1)) :
      trigTerm 1 x i * trigTerm 0 x (n-i) =
        ↑((2*n+1).choose (2*i+1))*trigTerm 1 x n := by
    have := Finset.mem_range.mp hi
    have h := Nat.choose_mul_factorial_mul_factorial (show 2*i+1 ≤ 2*n+1 by omega)
    rw [show 2*n+1-(2*i+1) = 2*(n-i) by omega] at h
    have q := congrArg (fun a : ℕ => (a:ℝ)) h
    push_cast at q
    simp only [trigTerm,add_zero]
    rw [show (-1:ℝ)^n = (-1:ℝ)^i*(-1:ℝ)^(n-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)],
      show x^(2*n+1) = x^(2*i+1)*x^(2*(n-i)) by rw [← pow_add]; congr 1; omega]
    field_simp
    rw [← q]; ring
  rw [Convolution,Finset.sum_congr rfl v,← Finset.sum_mul,e]
  unfold trigTerm
  rw [mul_pow,pow_succ (2:ℝ)]; ring

-- @288:65-68 DoubleAngleByOddBinomialConvolution
theorem exercise_4_5_25 (x : ℝ) : 2*sin x*cos x = sin (2*x) := by
  have h (j) : absolute (trigTerm j x) :=
    (exercise_4_4_20_b (trigUniform |x| (abs_nonneg _) j)).2 x (abs_le.mp le_rfl)
  have t := example_4_5_7 x
  have z := scaleOrdered 2 (theorem_4_3_29 (h 1) (h 0) t.1 t.2.1).2
  rw [mul_assoc]
  exact theorem_4_3_2 z (by simp_rw [doubleProduct]; exact (example_4_5_7 _).1)

abbrev IntegratedLogarithmicSlopeAndUnitRadius := @exercise_4_5_16 -- 287:93-99
abbrev HyperbolicJetsByDifferentiationAndExponentialLinearity := @exercise_4_5_22 -- 288:50-52
abbrev DoubleAngleByOddBinomialConvolution := @exercise_4_5_25 -- 288:65-68

end Trench.IntroductionToRealAnalysis.Chapter04
