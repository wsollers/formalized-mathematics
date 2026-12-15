import Bridger.RealAnalysisConstructive.Chapter07.TaylorSums
import Bridger.RealAnalysisConstructive.Chapter06.Functions

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter06
variable {x a b R : ℝ} {n : ℕ}

def harmonicCoeffs (a b : ℝ) : SeqR
  | 0 => a
  | 1 => b
  | n+2 => -harmonicCoeffs a b n/(((n:ℝ)+1)*(n+2))

def trigRow (d k : ℕ) (x : ℝ) := (-1:ℝ)^k*x^(2*k+d)/(2*k+d).factorial
def trigPoly (d n : ℕ) := sums (trigRow d) (n+1)

lemma harmonicParity (a b : ℝ) (n : ℕ) :
    harmonicCoeffs a b (2*n) = (-1)^n*a/(2*n).factorial ∧
    harmonicCoeffs a b (2*n+1) = (-1)^n*b/(2*n+1).factorial := by
  induction n with
  | zero => simp [harmonicCoeffs]
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2+1 = 2*n+1+2 by omega]
    constructor
    · rw [harmonicCoeffs,ih.1,pow_succ,Nat.factorial_succ,Nat.factorial_succ]; push_cast; field_simp; ring
    rw [harmonicCoeffs,ih.2,pow_succ,Nat.factorial_succ (2*n+1+1),Nat.factorial_succ (2*n+1)]; push_cast; field_simp; ring

theorem p278_l10 (n : ℕ) (x : ℝ) : definition_7_3_4 (harmonicCoeffs 0 1) (2*n+1) x = trigPoly 1 n x := by
  unfold definition_7_3_4 trigPoly sums
  induction n with
  | zero => norm_num [pref,Finset.sum_range_succ,term,trigRow,harmonicCoeffs]
  | succ n ih =>
    let u := fun i => term (harmonicCoeffs 0 1) i x
    let v := fun i => trigRow 1 i x
    change pref u (2*(n+1)+1+1) = pref v (n+1+1)
    rw [show 2*(n+1)+1+1 = (2*n+1+1)+1+1 by omega,Chapter03.step u,Chapter03.step u,ih,Chapter03.step v (n+1)]
    change _ + term (harmonicCoeffs 0 1) (2*(n+1)) x + term (harmonicCoeffs 0 1) (2*(n+1)+1) x = _
    simp [term,trigRow,(harmonicParity 0 1 (n+1)).1,(harmonicParity 0 1 (n+1)).2,v]
    <;> ring


theorem p278_l23 (n : ℕ) (x : ℝ) : definition_7_3_4 (harmonicCoeffs 1 0) (2*n) x = trigPoly 0 n x := by
  unfold definition_7_3_4 trigPoly sums
  induction n with
  | zero => norm_num [pref,term,trigRow,harmonicCoeffs]
  | succ n ih =>
    let u := fun i => term (harmonicCoeffs 1 0) i x
    let v := fun i => trigRow 0 i x
    change pref u (2*(n+1)+1) = pref v (n+1+1)
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,Chapter03.step u,Chapter03.step u,ih,Chapter03.step v (n+1)]
    change _ + term (harmonicCoeffs 1 0) (2*n+1) x + term (harmonicCoeffs 1 0) (2*(n+1)) x = _
    simp [term,trigRow,(harmonicParity 1 0 n).2,(harmonicParity 1 0 (n+1)).1,v]
    <;> ring


theorem lemma_7_5_1 (d : ℕ) (p : 0 ≤ R) :
    US (trigRow d) (Icc (-R) R) ∧ US (mags (trigRow d)) (Icc (-R) R) := by
  have h := (Real.summable_pow_div_factorial R).comp_injective
    (show Function.Injective (fun n : ℕ => 2*n+d) from fun i j k => by dsimp only at k; omega)
  apply theorem_7_1_19 (M := fun n : ℕ => R^(2*n+d) / ((2*n+d).factorial:ℝ)) (fun n => by positivity) ⟨_,ofSum h.hasSum⟩
  intro n x i; simp [trigRow,abs_div,abs_mul,abs_pow]; gcongr; exact abs_le.mpr i

theorem p278_l49 (x : ℝ) :
    trigPoly 0 5 0 = 1 ∧ trigPoly 1 5 0 = 0 ∧
    trigPoly 0 5 (-x) = trigPoly 0 5 x ∧ trigPoly 1 5 (-x) = -trigPoly 1 5 x ∧
    trigPoly 0 5 5 < 0 ∧ trigPoly 1 5 5 < 0 := by
  norm_num [trigPoly,sums,pref,Finset.sum_range_succ,trigRow,Nat.factorial] <;> ring

theorem definition_7_5_2_1 (x : ℝ) : Lim (fun n => trigPoly 1 n x) (sin x) :=
  ordered.mpr (ofSum (Real.hasSum_sin x))
theorem definition_7_5_2_2 (x : ℝ) : Lim (fun n => trigPoly 0 n x) (cos x) :=
  ordered.mpr (ofSum (Real.hasSum_cos x))

theorem p279_l33 (d n : ℕ) (x : ℝ) :
    trigRow d (n+1) x = (-x^2/(((2*n+d:ℕ):ℝ)+1)/(((2*n+d:ℕ):ℝ)+2))*trigRow d n x := by
  unfold trigRow
  rw [show 2*(n+1)+d = 2*n+d+2 by omega,pow_add,Nat.factorial_succ,Nat.factorial_succ,pow_succ (-1:ℝ)]
  push_cast; field_simp; ring

lemma trigBrackets {d : ℕ} {y : ℝ} (h : SumTo (fun k => trigRow d k x) y)
    (q : x^2 ≤ (((2*n+d:ℕ):ℝ)+1)*(((2*n+d:ℕ):ℝ)+2)) :
    y ∈ uIcc (trigPoly d n x) (trigPoly d (n+1) x) ∧
    |trigPoly d n x-y| ≤ |trigRow d (n+1) x| := by
  have t : falling (fun k => trigRow d k x) n := by
    apply p139_l36.mpr
    intro k l
    refine ⟨_,?_,div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)) (by positivity),p279_l33 d k x⟩
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    have w : x^2 ≤ (((2*k+d:ℕ):ℝ)+1)*(((2*k+d:ℕ):ℝ)+2) := q.trans (by gcongr)
    linarith
  obtain ⟨L,k,w⟩ := corollary_3_3_33 t (proposition_3_3_13 ⟨_,h⟩).1
  obtain rfl := tendsto_nhds_unique h k
  obtain ⟨A,B⟩ := w (n+1) (by omega)
  refine ⟨?_,B⟩
  rw [Chapter03.step _ (n+1)] at A; unfold trigPoly sums; rw [Chapter03.step _ (n+1),mem_uIcc]
  rcases le_total 0 (trigRow d (n+1) x) with l|l
  · rw [abs_of_nonneg l] at A
    left; constructor <;> linarith [le_abs_self (pref (fun k => trigRow d k x) (n+1)+trigRow d (n+1) x-y),
      neg_le_abs (pref (fun k => trigRow d k x) (n+1)+trigRow d (n+1) x-y),
      le_abs_self (y-pref (fun k => trigRow d k x) (n+1)),neg_le_abs (y-pref (fun k => trigRow d k x) (n+1))]
  rw [abs_of_nonpos l] at A
  right; constructor <;> linarith [le_abs_self (pref (fun k => trigRow d k x) (n+1)+trigRow d (n+1) x-y),
    neg_le_abs (pref (fun k => trigRow d k x) (n+1)+trigRow d (n+1) x-y),
    le_abs_self (y-pref (fun k => trigRow d k x) (n+1)),neg_le_abs (y-pref (fun k => trigRow d k x) (n+1))]

theorem p278_l38 (i : |x| ≤ n) :
    |trigPoly 1 n x-sin x| ≤ |trigRow 1 (n+1) x| ∧
    |trigPoly 0 n x-cos x| ≤ |trigRow 0 (n+1) x| := by
  have w (d : ℕ) : x^2 ≤ (((2*n+d:ℕ):ℝ)+1)*(((2*n+d:ℕ):ℝ)+2) := by
    rw [← sq_abs,sq]; push_cast; gcongr <;> linarith
  exact ⟨(trigBrackets (d := 1) (n := n) (ofSum (Real.hasSum_sin x)) (w 1)).2,
    (trigBrackets (d := 0) (n := n) (ofSum (Real.hasSum_cos x)) (w 0)).2⟩

theorem proposition_7_5_3_1 (p : 0 < R) (r : R ≤ n) (i : x ∈ Ioo (-R) R) :
    sin x ∈ uIcc (trigPoly 1 n x) (trigPoly 1 (n+1) x) ∧
    cos x ∈ uIcc (trigPoly 0 n x) (trigPoly 0 (n+1) x) := by
  have w (d : ℕ) : x^2 ≤ (((2*n+d:ℕ):ℝ)+1)*(((2*n+d:ℕ):ℝ)+2) := by
    rw [← sq_abs,sq]; push_cast; gcongr <;> linarith [abs_lt.mpr i]
  exact ⟨(trigBrackets (d := 1) (n := n) (ofSum (Real.hasSum_sin x)) (w 1)).1,
    (trigBrackets (d := 0) (n := n) (ofSum (Real.hasSum_cos x)) (w 0)).1⟩

theorem proposition_7_5_3_2 : sin 0 = 0 ∧ cos 0 = 1 := ⟨sin_zero,cos_zero⟩
theorem proposition_7_5_3_3 (x : ℝ) : sin (-x) = -sin x ∧ cos (-x) = cos x := ⟨sin_neg x,cos_neg x⟩
theorem proposition_7_5_3_4 : UD sin cos univ ∧ UD cos (fun x => -sin x) univ :=
  ⟨summary_6_2_11_1,summary_6_2_11_2⟩

theorem corollary_7_5_4 (A B : ℝ) :
    let f := fun x => A*sin x+B*cos x
    let g := fun x => A*cos x-B*sin x
    UD f g univ ∧ UD g (fun x => -f x) univ := by
  intro f g
  constructor
  · simpa [f,g,sub_eq_add_neg] using theorem_6_2_3_sum
      (scaleD A summary_6_2_11_1) (scaleD B summary_6_2_11_2)
  apply replaceD (subD (scaleD A summary_6_2_11_2) (scaleD B summary_6_2_11_1))
    (fun _ _ => rfl)
  intro x _; unfold f; ring

theorem proposition_7_5_5 (x : ℝ) : sin x^2+cos x^2 = 1 := by
  have t : UD (fun x => sin x^2+cos x^2) (fun _ => 0) univ := by
    apply smoothD ordConnected_univ _ (constantUC _ _)
    intro y _
    apply (((hasDerivAt_sin y).pow 2).add ((hasDerivAt_cos y).pow 2)).congr_deriv
    norm_num; ring
  simpa using corollary_6_3_3 ordConnected_univ t (fun _ _ => rfl) (x := x) trivial (y := 0) trivial

theorem p280_l20_counterexample : cos 0 ≠ cos 0*sin 0+(-sin 0)*cos 0 := by norm_num

theorem proposition_7_5_6 {f g : ℝ → ℝ} {S : Set ℝ} (w : OrdConnected S) (i : 0 ∈ S)
    (d : UD f g S) (k : UD g (fun t => -f t) S) (j : x ∈ S) :
    f x = f 0*cos x+g 0*sin x := by
  let F := fun t => f t-(g 0*sin t+f 0*cos t)
  let G := fun t => g t-(g 0*cos t-f 0*sin t)
  have A : UD F G S := subD d (restrictD (corollary_7_5_4 _ _).1 (subset_univ _))
  have B : UD G (fun t => -F t) S := by
    apply replaceD (subD k (restrictD (corollary_7_5_4 (g 0) (f 0)).2 (subset_univ _)))
      (fun _ _ => rfl); intro t _; unfold F; ring
  have E : UD (fun t => F t^2+G t^2) (fun _ => 0) (uIcc 0 x) := by
    apply fromWithin ordConnected_Icc _ (constantUC _ _)
    intro t l
    have C := withinD (restrictD A (w.uIcc_subset i j)) l
    have D := withinD (restrictD B (w.uIcc_subset i j)) l
    apply ((C.pow 2).add (D.pow 2)).congr_deriv; norm_num; ring
  have Z := corollary_6_3_3 ordConnected_Icc E (fun _ _ => rfl) right_mem_uIcc left_mem_uIcc
  have Y : F x^2+G x^2 = 0 := by simpa [F,G] using Z
  have Q : F x = 0 := by nlinarith [sq_nonneg (G x)]
  unfold F at Q; linarith
abbrev p280_l20_corrected := @proposition_7_5_6

abbrev corollary_7_5_7_1 := Real.sin_add
abbrev corollary_7_5_7_2 := Real.cos_add
abbrev exercise_7_5_1 := @lemma_7_5_1
theorem exercise_7_5_2 (a b : ℝ) :
    sin (a+b) = sin a*cos b+cos a*sin b ∧ cos (a+b) = cos a*cos b-sin a*sin b := by
  have u : UD (fun t => sin (a+t)) (fun t => cos (a+t)) univ := by
    intro e p; obtain ⟨r,q,k⟩ := summary_6_2_11_1 e p
    exact ⟨r,q,fun x _ y _ n l => by
      simpa [dq,definition_6_1_1] using k (a+x) trivial (a+y) trivial (by simpa using n) (by simpa using l)⟩
  have v : UD (fun t => cos (a+t)) (fun t => -sin (a+t)) univ := by
    intro e p; obtain ⟨r,q,k⟩ := summary_6_2_11_2 e p
    exact ⟨r,q,fun x _ y _ n l => by
      simpa [dq,definition_6_1_1] using k (a+x) trivial (a+y) trivial (by simpa using n) (by simpa using l)⟩
  have w : UD (fun t => -sin (a+t)) (fun t => -cos (a+t)) univ := by simpa using scaleD (-1) u
  exact ⟨by simpa using proposition_7_5_6 ordConnected_univ trivial u v (mem_univ b),
    by simpa [sub_eq_add_neg] using proposition_7_5_6 ordConnected_univ trivial v w (mem_univ b)⟩

abbrev SineRecursion := @p278_l10
abbrev CosineRecursion := @p278_l23
abbrev TrigUniformAbsolute := @lemma_7_5_1
abbrev FifthTrigPlot := @p278_l49
abbrev SineSeriesDefinition := @definition_7_5_2_1
abbrev CosineSeriesDefinition := @definition_7_5_2_2
abbrev TrigRatio := @p279_l33
abbrev FirstDeletedTerm := @p278_l38
abbrev ConsecutiveTrigPanels := @proposition_7_5_3_1
abbrev TrigInitialValues := @proposition_7_5_3_2
abbrev TrigParity := @proposition_7_5_3_3
abbrev TrigUniformDerivatives := @proposition_7_5_3_4
abbrev HarmonicODE := @corollary_7_5_4
abbrev TrigEnergy := @proposition_7_5_5
abbrev SwappedOscillator := @p280_l20_counterexample
abbrev OscillatorUniqueness := @proposition_7_5_6
abbrev OscillatorCorrection := @p280_l20_corrected
abbrev SineAddition := @corollary_7_5_7_1
abbrev CosineAddition := @corollary_7_5_7_2
abbrev UniformTrigExercise := @exercise_7_5_1
abbrev AdditionExercise := @exercise_7_5_2

end
end Bridger.RealAnalysisConstructive.Chapter07
