import Bridger.RealAnalysisConstructive.Chapter03.Trigonometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology

def reciprocalFact (n : ℕ) : ℝ := 1/n.factorial

lemma expSeries (x : ℝ) : SumTo (fun i => x^i/(i.factorial:ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact ofSum (NormedSpace.expSeries_div_hasSum_exp x)

lemma factStep (n : ℕ) : reciprocalFact (n+1) = harm n*reciprocalFact n := by
  unfold reciprocalFact harm; rw [Nat.factorial_succ]; push_cast; simp [one_div,mul_inv_rev,mul_comm]

theorem example_3_3_37 : reciprocalFact 0 = 1 ∧
    (∀ n, reciprocalFact (n+1) = reciprocalFact n/((n:ℝ)+1)) ∧
    ratio reciprocalFact = harm ∧ Lim (ratio reciprocalFact) 0 ∧
    SumTo reciprocalFact (exp 1) := by
  have h : ratio reciprocalFact = harm := by
    ext i
    rw [ratio,factStep,mul_div_cancel_right₀ _ (show reciprocalFact i ≠ 0 by
      unfold reciprocalFact; positivity)]
  exact ⟨by simp [reciprocalFact],fun n => by rw [factStep,harm]; ring,h,
    h.symm ▸ p133_l119.1,by unfold reciprocalFact; simpa using expSeries 1⟩

theorem p141_l57 (n : ℕ) (p : 0 < n) :
    pref reciprocalFact (n+2) ≤ exp 1 ∧
    exp 1 ≤ pref reciprocalFact (n+1)+reciprocalFact (n+1)/(1-harm (n+1)) ∧
    exp 1 ≤ pref reciprocalFact (n+1)+1/((n.factorial:ℝ)*n) := by
  have q : (0:ℝ) < n := by exact_mod_cast p
  have u : harm (n+1) < 1 := (div_lt_one (by positivity)).mpr (by push_cast; linarith)
  have pos (k : ℕ) : 0 ≤ reciprocalFact k := by unfold reciprocalFact; positivity
  obtain ⟨S,t,b,c⟩ := theorem_3_3_22 (l := 0) le_rfl (posHarm _).le u (pos (n+1))
    (fun i h => ⟨by rw [zero_mul]; exact pos _,by
      rw [factStep]; exact mul_le_mul_of_nonneg_right (harmAnti h) (pos i)⟩)
  rw [tendsto_nhds_unique t example_3_3_37.2.2.2.2] at b c
  simp only [sub_zero,div_one] at b
  have e : reciprocalFact (n+1)/(1-harm (n+1)) ≤ 1/((n.factorial:ℝ)*n) := by
    rw [div_le_iff₀ (sub_pos.mpr u),factStep]
    unfold harm reciprocalFact
    push_cast; field_simp; nlinarith
  rw [step _ (n+1)]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem p142_l03 :
    (1+1+1/2 < exp 1 ∧ exp 1 < 1+1+1) ∧
    (1+1+1/2+1/6 < exp 1 ∧ exp 1 < 1+1+1/2+1/4) ∧
    (2+51/72 < exp 1 ∧ exp 1 < 2+52/72) ∧ |exp 1-2.72| < 0.005 := by
  rw [abs_lt]; exact ⟨⟨by linarith [exp_one_gt_d9],by linarith [exp_one_lt_d9]⟩,
    ⟨by linarith [exp_one_gt_d9],by linarith [exp_one_lt_d9]⟩,
    ⟨by linarith [exp_one_gt_d9],by linarith [exp_one_lt_d9]⟩,
    by linarith [exp_one_gt_d9],by linarith [exp_one_lt_d9]⟩

theorem p142_l11_counterexample :
    (-1:ℝ)^1/(Nat.factorial (1+1):ℝ) ≠ signed reciprocalFact 1 ∧
    pref (fun n => (-1:ℝ)^n/(Nat.factorial (n+1):ℝ)) 4 ≠ 9/24 ∧
    pref (signed reciprocalFact) 4 ≠ 9/24 := by
  norm_num [signed,reciprocalFact,pref,sum_range_succ,Nat.factorial]

theorem p142_l11_corrected : signed reciprocalFact 0 = 1 ∧
    (∀ n, signed reciprocalFact (n+1) = -signed reciprocalFact n/((n:ℝ)+1)) ∧
    SumTo (signed reciprocalFact) (1/exp 1) ∧ pref (signed reciprocalFact) 5 = 9/24 ∧
    |9/24-1/exp 1| ≤ 1/120 := by
  have h : SumTo (signed reciprocalFact) (1/exp 1) := by
    unfold signed reciprocalFact
    simpa [div_eq_mul_inv,exp_neg] using expSeries (-1)
  have q : pref (signed reciprocalFact) 5 = 9/24 := by
    norm_num [pref,sum_range_succ,signed,reciprocalFact,Nat.factorial]
  have v : ∀ n, 0 ≤ reciprocalFact n := fun n => by unfold reciprocalFact; positivity
  have d : Antitone reciprocalFact := by
    apply antitone_nat_of_succ_le
    intro n
    rw [factStep]
    exact mul_le_of_le_one_left (v n) ((div_le_one (by positivity)).mpr (by simp))
  obtain ⟨S,k,w⟩ := exercise_3_3_8_c v d (proposition_3_3_13 ⟨_,example_3_3_37.2.2.2.2⟩).1
  have r := (w 5 (by decide)).2
  rw [tendsto_nhds_unique k h,q] at r
  refine ⟨by simp [signed,reciprocalFact],fun n => ?_,h,q,?_⟩
  · rw [signed,signed,pow_succ,factStep,harm]; ring
  · norm_num [signed,reciprocalFact,Nat.factorial] at r ⊢; exact r

theorem p142_l41 :
    0.3667 < 1/exp 1 ∧ 1/exp 1 < 0.3833 ∧ |1/exp 1-0.3679| < 0.00005 := by
  have u := one_div_lt_one_div_of_lt (by norm_num) exp_one_gt_d9
  have v := one_div_lt_one_div_of_lt (exp_pos _) exp_one_lt_d9
  rw [abs_lt]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def scaledFact (a : ℝ) (i : ℕ) : ℝ := a^(i+1)*(i+1).factorial/((i:ℝ)+1)^(i+1)
theorem p144_l44 (a : ℝ) (i : ℕ) :
    scaledFact a (i+1) = scaledFact a i*(a/(1+1/((i:ℝ)+1))^(i+1)) := by
  unfold scaledFact
  rw [Nat.factorial_succ (i+1),pow_succ a (i+1),pow_succ _ (i+1)]
  push_cast
  rw [show 1+1/((i:ℝ)+1) = (i+1+1)/(i+1) by field_simp <;> ring,div_pow]
  field_simp

theorem exercise_3_3_3_d (a : ℝ) :
    (|a| < exp 1 → Absolute (scaledFact a)) ∧
    (exp 1 ≤ |a| → ¬Conv (scaledFact a)) := by
  by_cases p : a = 0
  · subst a
    exact ⟨fun _ => ⟨0,by simp [Absolute,definition_3_3_26,SumTo,Lim,pref,scaledFact]⟩,
      fun t => False.elim ((exp_pos 1).not_ge (by simpa using t))⟩
  have pos (i : ℕ) : scaledFact a i ≠ 0 := by
    unfold scaledFact
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ p) (by positivity)) (by positivity)
  constructor
  · intro q
    apply (corollary_3_3_28 ((div_lt_one (exp_pos _)).mpr q)
      (Eventually.of_forall pos) _).1
    have h := (tendsto_add_atTop_iff_nat 1).mpr proposition_3_2_11
    apply ((tendsto_const_nhds (x := |a|)).div h (exp_pos _).ne').congr
    intro n
    rw [ratio,p144_l44,mul_div_cancel_left₀ _ (pos _),abs_div,abs_of_pos
      (by positivity : (0:ℝ) < (1+1/((n:ℝ)+1))^(n+1))]
    simp
  · intro q
    have m : Monotone (fun i => |scaledFact a i|) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [p144_l44,abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < (1+1/((i:ℝ)+1))^(i+1))]
      apply le_mul_of_one_le_right (abs_nonneg _)
      apply (one_le_div (by positivity)).mpr
      simpa using (p148_l33 (i+1) (by omega)).1.trans q
    apply corollary_3_3_14
    intro h
    have l := ge_of_tendsto h.abs (Eventually.of_forall fun i => m (Nat.zero_le i))
    exact (abs_pos.mpr (pos 0)).not_ge (by simpa using l)

theorem exercise_3_3_3_a : Absolute (scaledFact 1) :=
  (exercise_3_3_3_d 1).1 (by rw [abs_one]; linarith [exp_one_gt_two])
theorem exercise_3_3_3_b : Absolute (scaledFact 2) :=
  (exercise_3_3_3_d 2).1 (by simpa using exp_one_gt_two)
theorem exercise_3_3_3_c : Tendsto (pref (scaledFact 3)) atTop atTop :=
  (escapesUp fun i => by unfold scaledFact; positivity).mp
    ((exercise_3_3_3_d 3).2 (by simpa using exp_one_lt_three.le))

def bessel (x : ℝ) (n : ℕ) : ℝ := x^(2*n)/(4^n*(n.factorial:ℝ)^2)
lemma besselStep (x : ℝ) (i : ℕ) :
    bessel x (i+1) = (x^2/(4*((i:ℝ)+1)^2))*bessel x i := by
  unfold bessel; rw [Nat.mul_succ,pow_add,pow_succ 4,Nat.factorial_succ]
  push_cast; field_simp <;> ring
lemma besselPos (x : ℝ) (i : ℕ) : 0 ≤ bessel x i := by
  unfold bessel; rw [pow_mul]; positivity
theorem exercise_3_3_7_a (x : ℝ) : Absolute (bessel x) := by
  obtain ⟨N,u⟩ := exists_nat_gt (x^2)
  obtain ⟨_,S,t,_⟩ := proposition_3_3_21 (M := N) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (fun i _ => besselPos x i) (fun i k => by
      rw [besselStep]
      apply mul_le_mul_of_nonneg_right _ (besselPos _ _)
      have l : (N:ℝ) ≤ i := by exact_mod_cast k
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (i:ℝ)])
  exact absolute_iff.mpr ((positiveSum (besselPos _)).mp ⟨S,t⟩)

theorem exercise_3_3_7_b : ∃ S, SumTo (bessel 2) S ∧
    1/((Nat.factorial 20:ℝ)^2) ≤ S-pref (bessel 2) 20 ∧
    S-pref (bessel 2) 20 ≤ (1/((Nat.factorial 20:ℝ)^2))/(1-1/21^2) := by
  obtain ⟨S,t,b,c⟩ := theorem_3_3_22 (l := 0) le_rfl (by norm_num : (0:ℝ) ≤ 1/21^2)
    (by norm_num) (besselPos 2 20) (fun i k => by
      refine ⟨by rw [zero_mul]; exact besselPos _ _,?_⟩
      rw [besselStep]
      apply mul_le_mul_of_nonneg_right _ (besselPos _ _)
      have l : (20:ℝ) ≤ i := by exact_mod_cast k
      rw [div_le_iff₀ (by positivity)]; nlinarith)
  exact ⟨S,t,by norm_num [bessel] at b ⊢; exact b,by norm_num [bessel] at c ⊢; exact c⟩

def cosTerm (x : ℝ) (n : ℕ) := (-1:ℝ)^n*x^(2*n)/(Nat.factorial (2*n):ℝ)
theorem exercise_3_3_9 (x : ℝ) :
    Absolute (cosTerm x) ∧ Lim (cosTerm x) 0 ∧
    ∃ N, falling (cosTerm x) N ∧ ∀ n ≥ N,
      |pref (cosTerm x) n-cos x| ≤ |x|^(2*n)/(Nat.factorial (2*n):ℝ) := by
  have t : SumTo (cosTerm x) (cos x) := ofSum (Real.hasSum_cos x)
  have k := (proposition_3_3_13 ⟨_,t⟩).1
  obtain ⟨N,l⟩ := exists_nat_gt (x^2)
  have f : falling (cosTerm x) N := by
    apply p139_l36.mpr
    intro i h
    have u : x^2 < (i:ℝ) := l.trans_le (by exact_mod_cast h)
    refine ⟨-x^2/((2*i+2)*(2*i+1)),?_,div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity),?_⟩
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · unfold cosTerm
      rw [Nat.mul_succ,pow_add,pow_succ (-1:ℝ),Nat.factorial_succ,Nat.factorial_succ]
      push_cast; field_simp <;> ring
  obtain ⟨S,v,w⟩ := corollary_3_3_33 f k
  rw [tendsto_nhds_unique v t] at w
  exact ⟨absolute_iff.mpr (Real.hasSum_cos x).summable,k,N,f,fun n h => by
    simpa [cosTerm,abs_div,abs_mul,abs_pow] using (w n h).2⟩

abbrev FactorialSeries := @example_3_3_37
abbrev EulerRemainder := @p141_l57
abbrev ThreeEulerBrackets := @p142_l03
abbrev FactorialOffByOne := @p142_l11_counterexample
abbrev AlternatingEuler := @p142_l11_corrected
abbrev DecimalReciprocal := @p142_l41
abbrev ScaledFactorialStep := @p144_l44
abbrev FactorialBaseOne := @exercise_3_3_3_a
abbrev FactorialBaseTwo := @exercise_3_3_3_b
abbrev FactorialBaseThree := @exercise_3_3_3_c
abbrev FactorialCutoff := @exercise_3_3_3_d
abbrev BesselAllArguments := @exercise_3_3_7_a
abbrev BesselTwenty := @exercise_3_3_7_b
abbrev CosineTruncation := @exercise_3_3_9

end
end Bridger.RealAnalysisConstructive.Chapter03
