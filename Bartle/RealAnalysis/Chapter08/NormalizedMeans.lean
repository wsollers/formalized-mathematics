import Bartle.RealAnalysis.Chapter08.ExpEstimates

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Real Set Filter Topology Chapter03 Chapter06

theorem exercise_8_3_8 (f : ℝ → ℝ) (d : ∀ x, HasDerivAt f (f x) x) :
    ∃ K : ℝ, ∀ x, f x = K*exp x := by
  refine ⟨f 0,fun x => sub_eq_zero.mp ?_⟩
  exact zeroSolution (f := fun y => f y-f 0*exp y) (a := 0)
    (fun t => (d t).sub ((Real.hasDerivAt_exp t).const_mul _)) (by simp) x
abbrev ScalarExponentialSolutions := @exercise_8_3_8

theorem p258_l24 (x : ℝ) : 1+x ≤ exp x ∧ (1+x = exp x ↔ x = 0) := by
  rw [add_comm]
  exact ⟨add_one_le_exp _,⟨fun e => Classical.byContradiction fun h => (add_one_lt_exp h).ne e,
    by rintro rfl; simp⟩⟩
abbrev FullTangentWithEquality := @p258_l24

theorem p258_l24_domain_counterexample :
    (0:ℝ) < 1 ∧ (0:ℝ) < 3 ∧ (1:ℝ)/((1+3)/2)-1 < 0 := by norm_num
abbrev NegativeMeanSubstitution := @p258_l24_domain_counterexample

theorem exercise_8_3_9 {n : ℕ} (p : 0 < n) (a : Fin n → ℝ) (h : ∀ i, 0 < a i) :
    let A := (∑ i, a i)/n
    let G := (∏ i, a i) ^ (1/(n:ℝ))
    G ≤ A ∧ (G = A ↔ ∀ i j, a i = a j) := by
  let A := (∑ i, a i)/n
  let u i := a i/A
  haveI : Nonempty (Fin n) := ⟨⟨0,p⟩⟩
  have P : 0 < A := div_pos (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty) (by positivity)
  have q (i) : 0 < u i := div_pos (h i) P
  have s : ∑ i, (u i-1) = 0 := by
    simp only [u,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [sub_eq_zero,div_eq_iff P.ne']; unfold A; field_simp
  have z : ∏ i, exp (u i-1) = 1 := by rw [← Real.exp_sum,s,exp_zero]
  have l (i) : u i ≤ exp (u i-1) := by linarith [(p258_l24 (u i-1)).1]
  have e : (∏ i, u i) = (∏ i, a i)/A^n := by simp [u,Finset.prod_div_distrib]
  have M : ∏ i, a i ≤ A^n := by
    rw [← div_le_one (by positivity),← e,← z]
    exact Finset.prod_le_prod (fun i _ => (q i).le) (fun i _ => l i)
  have T : (A^n)^(1/(n:ℝ)) = A := by
    rw [← rpow_natCast,← rpow_mul P.le,mul_one_div,div_self (by positivity),rpow_one]
  have R := strictMonoOn_rpow_Ici_of_exponent_pos (by positivity : (0:ℝ) < 1/n)
  have b : 0 < ∏ i, a i := Finset.prod_pos fun i _ => h i
  refine ⟨(rpow_le_rpow b.le M (by positivity : (0:ℝ) ≤ 1/n)).trans_eq T,⟨?_,?_⟩⟩
  · intro E
    have w (i) : u i = 1 := by
      by_contra t
      have r : u i < exp (u i-1) := by
        have y := add_one_lt_exp (sub_ne_zero.mpr t)
        linarith
      have v := Finset.prod_lt_prod (s := Finset.univ) (fun j _ => q j)
        (fun j _ => l j) ⟨i,Finset.mem_univ _,r⟩
      rw [z,e,div_lt_one (by positivity)] at v
      exact (R b.le (show 0 ≤ A^n by positivity) v).ne (E.trans T.symm)
    exact fun i j => ((div_eq_one_iff_eq P.ne').mp (w i)).trans
      ((div_eq_one_iff_eq P.ne').mp (w j)).symm
  intro w
  let j : Fin n := ⟨0,p⟩
  have u : A = a j := by
    unfold A
    rw [Finset.sum_congr rfl (g := fun _ => a j) (fun i _ => w i j)]
    simp [nsmul_eq_mul]; field_simp
  have d : ∏ i, a i = A^n := by
    rw [u,Finset.prod_congr rfl (g := fun _ => a j) (fun i _ => w i j)]; simp
  rw [d]; exact T
abbrev ArithmeticGeometricEquality := @exercise_8_3_9

theorem hint_8_3_10 (n : ℕ) (p : 1 ≤ n) :
    (log (1+1/(n:ℝ))-log 1)/(1/n) = log (eu n) := by
  rw [eu,log_pow,log_one,sub_zero]; field_simp
abbrev EulerLogSecants := @hint_8_3_10

theorem exercise_8_3_10 :
    Lim (fun n => (log (1+1/(n:ℝ))-log 1)/(1/n)) 1 ∧ deriv log 1 = 1 := by
  have t := (continuousAt_log (exp_pos 1).ne').tendsto.comp example_3_3_6.2.2.1
  rw [log_exp] at t
  have v := t.congr' ((eventually_ge_atTop 1).mono fun n p => (hint_8_3_10 n p).symm)
  refine ⟨v,?_⟩
  have q : Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝[≠] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using example_3_1_6_a.const_add 1,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n p
    exact ne_of_gt (lt_add_of_pos_right _ (by positivity))
  have d := (hasDerivAt_iff_tendsto_slope.mp
    (differentiableAt_log one_ne_zero).hasDerivAt).comp q
  refine tendsto_nhds_unique ?_ v
  simpa [Function.comp_def,slope_def_field] using d
abbrev NaturalLogSlopeFromEuler := @exercise_8_3_10

abbrev exercise_8_3_11_a := @theorem_8_3_11_a
abbrev ExercisePowerOfUnity := @exercise_8_3_11_a
abbrev exercise_8_3_11_b := @theorem_8_3_11_b
abbrev ExercisePositivePower := @exercise_8_3_11_b
abbrev exercise_8_3_11_c := @theorem_8_3_11_c
abbrev ExerciseProductPower := @exercise_8_3_11_c
abbrev exercise_8_3_11_d := @theorem_8_3_11_d
abbrev ExerciseQuotientPower := @exercise_8_3_11_d
abbrev exercise_8_3_12_a := @theorem_8_3_12_a
abbrev ExerciseExponentAddition := @exercise_8_3_12_a
abbrev exercise_8_3_12_b := @theorem_8_3_12_b
abbrev ExerciseExponentMultiplication := @exercise_8_3_12_b
abbrev exercise_8_3_12_c := @theorem_8_3_12_c
abbrev ExerciseExponentNegation := @exercise_8_3_12_c
abbrev exercise_8_3_12_d := @theorem_8_3_12_d
abbrev ExerciseExponentComparison := @exercise_8_3_12_d

end
end Bartle.RealAnalysis.Chapter08
