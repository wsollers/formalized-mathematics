import Bridger.RealAnalysisConstructive.Chapter03.Trigonometric

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology

variable {a b : SeqR} {x y : ℝ}

theorem exercise_3_3_2_b (x : ℝ) {p : ℝ} (h : 1 < p) :
    Absolute (fun i => wave sin x i/((i:ℝ)+1)^p) := by
  apply theorem_3_3_17_1 _ ((proposition_3_3_18 p).1.mpr h)
  filter_upwards with i
  rw [abs_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < ((i:ℝ)+1)^p)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)

def fraction (d i : ℕ) : ℝ := (((i:ℝ)+1)^2-1)/(((i:ℝ)+1)^d+(i+1)+1)
theorem exercise_3_3_2_c :
    Tendsto (pref (fraction 3)) atTop atTop ∧ Absolute (fraction 4) := by
  have u (i : ℕ) : (1:ℝ) ≤ (i:ℝ)+1 := by simp
  have p (d i : ℕ) : 0 ≤ fraction d i :=
    div_nonneg (by nlinarith [u i]) (by positivity)
  constructor
  · apply theorem_3_3_17_2 (s := fun i => (1/4)*harm i)
    · filter_upwards [eventually_ge_atTop 1] with i h
      have v : (1:ℝ) ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (posHarm _).le)]
      unfold fraction harm; field_simp; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) i) 3]
    · rintro ⟨z,h⟩
      have e (i : ℕ) : (4:ℝ)*(1/4*harm i) = harm i := by ring
      exact p133_l119.2 ⟨4*z,by simpa only [e] using SumTo.scale h 4⟩
  · apply theorem_3_3_17_1 _ remark_3_3_20.2
    filter_upwards with i
    rw [abs_abs,abs_of_nonneg (p _ _),ps,rpow_two,fraction]
    field_simp; nlinarith [u i]

theorem exercise_3_3_2_d :
    Tendsto (pref (fun i => cos (harm i))) atTop atTop ∧
    Tendsto (pref (fun i => sin (harm i))) atTop atTop := by
  have k : Lim (fun i => cos (harm i)) 1 := by simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp p133_l119.1
  constructor
  · apply escapeOfPositive (k.eventually_const_le zero_lt_one)
    exact corollary_3_3_14 fun h => one_ne_zero (tendsto_nhds_unique k h)
  · apply theorem_3_3_17_2 (s := fun i => (1/2)*harm i)
    · filter_upwards with i
      have u := posHarm i
      have v : harm i ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2*harm i)]
      nlinarith [sin_gt_sub_cube u,mul_le_mul_of_nonneg_right
        (show (harm i)^2 ≤ 1 by nlinarith) u.le]
    · rintro ⟨z,h⟩
      have e (i : ℕ) : (2:ℝ)*(1/2*harm i) = harm i := by ring
      exact p133_l119.2 ⟨2*z,by simpa only [e] using SumTo.scale h 2⟩

def rootStep (i : ℕ) := √((i:ℝ)+1+1)-√((i:ℝ)+1)
theorem p144_l78 (i : ℕ) :
    rootStep i*(√((i:ℝ)+1+1)+√((i:ℝ)+1)) = 1 := by
  rw [rootStep,mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring
theorem exercise_3_3_4 : Lim rootStep 0 ∧ Tendsto (pref rootStep) atTop atTop := by
  have u : Tendsto (fun i : ℕ => √((i:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun i => by simp)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  constructor
  · have v : Tendsto (fun i : ℕ => √((i:ℝ)+1+1)+√((i:ℝ)+1)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by positivity)) u
    apply v.inv_tendsto_atTop.congr
    intro i
    change (√((i:ℝ)+1+1)+√((i:ℝ)+1))⁻¹ = _
    rw [← one_div,div_eq_iff (by positivity)]
    exact (p144_l78 i).symm
  · have e (i : ℕ) : pref rootStep i = √((i:ℝ)+1)-1 := by
      induction i with
      | zero => simp
      | succ i ih => rw [step,ih,rootStep,Nat.cast_succ]; ring
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [u.eventually (eventually_ge_atTop (r+1))] with i p
    rw [e]; linarith

theorem exercise_3_3_5_add (h : SumTo a x) (k : SumTo b y) :
    SumTo (fun i => a i+b i) (x+y) := by simpa using proposition_3_3_3 h k 1 1

def halfPower (i : ℕ) := √(harm i)
def alternatingRoot := signed halfPower
theorem p144_l93 :
    Conditional alternatingRoot ∧ ∀ i, alternatingRoot i*alternatingRoot i = harm i := by
  have p : ∀ i, 0 ≤ halfPower i := fun _ => Real.sqrt_nonneg _
  have d : Antitone halfPower := fun _ _ l => Real.sqrt_le_sqrt (harmAnti l)
  have v : Lim halfPower 0 := by unfold halfPower; simpa using p133_l119.1.sqrt
  refine ⟨⟨exercise_3_3_14 p d v,?_⟩,fun i => ?_⟩
  · intro h
    apply p133_l119.2
    apply theorem_3_3_17_1 _ h
    filter_upwards with i
    have k : harm i ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    rw [abs_of_pos (posHarm _),alternatingRoot,signed,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,abs_of_nonneg (p _)]
    exact (le_sqrt (posHarm _).le (posHarm _).le).mpr (by nlinarith [posHarm i])
  · rw [← sq,alternatingRoot,signed,mul_pow,← pow_mul,mul_comm i 2,pow_mul,neg_one_sq,
      one_pow,one_mul,halfPower,Real.sq_sqrt (posHarm i).le]

theorem exercise_3_3_5_counterexample :
    Conv alternatingRoot ∧ Tendsto (pref (fun i => alternatingRoot i*alternatingRoot i)) atTop atTop :=
  ⟨p144_l93.1.1,by simpa only [p144_l93.2] using proposition_3_3_16⟩

theorem exercise_3_3_5_corrected (h : Absolute a) (k : Conv b) :
    Absolute (fun i => a i*b i) := by
  obtain ⟨B,p⟩ := (proposition_3_3_13 k).2
  obtain ⟨A,t⟩ := h
  apply theorem_3_3_17_1 _ ⟨_,SumTo.scale t B⟩
  filter_upwards with i
  rw [abs_abs,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (p i).le (abs_nonneg _)

theorem exercise_3_3_5_value :
    ∃ a b : SeqR, SumTo a 1 ∧ SumTo b 1 ∧ SumTo (fun i => a i*b i) 0 ∧ (0:ℝ) ≠ 1*1 := by
  let delta (j i : ℕ) : ℝ := if i = j then 1 else 0
  have t (j : ℕ) : SumTo (delta j) 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with i l
    simp [pref,delta,l]
  refine ⟨delta 0,delta 1,t 0,t 1,?_,by norm_num⟩
  have e (i : ℕ) : delta 0 i*delta 1 i = 0 := by by_cases h : i = 0 <;> simp [delta,h]
  simp [SumTo,Lim,pref,e]

theorem exercise_3_3_13 : Conv (fun i => (((i:ℝ)+1)/(i+1+1))^((i+1)*(i+2))) := by
  apply theorem_3_3_17_1 _ ⟨_,example_3_3_6⟩
  filter_upwards with i
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((i:ℝ)+1) by
    linarith [posHarm i,show 1/((i:ℝ)+1) = harm i by rfl]) (i+1)
  have u : (2:ℝ) ≤ (1+1/((i:ℝ)+1))^(i+1) := by
    push_cast at h; rw [mul_one_div,div_self (by positivity)] at h; norm_num at h; simpa [one_div] using h
  rw [abs_of_nonneg (by positivity),show ((i:ℝ)+1)/(i+1+1) = (1+1/((i:ℝ)+1))⁻¹ by
    field_simp <;> ring,inv_pow,pow_mul,← one_div]
  exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ (by norm_num) u (i+1)).trans
    (pow_le_pow_right₀ (by linarith) (by omega)))

abbrev SinePowerMajorant := @exercise_3_3_2_b
abbrev TwoRationalSeries := @exercise_3_3_2_c
abbrev ReciprocalAngles := @exercise_3_3_2_d
abbrev RootStepSeries := @exercise_3_3_4
abbrev ConjugateStep := @p144_l78
abbrev SumSeries := @exercise_3_3_5_add
abbrev SignedRootSeries := @p144_l93
abbrev ProductHarmonic := @exercise_3_3_5_counterexample
abbrev ProductWithAbsoluteFactor := @exercise_3_3_5_corrected
abbrev WrongProductValue := @exercise_3_3_5_value
abbrev BernoulliSeries := @exercise_3_3_13

end
end Bridger.RealAnalysisConstructive.Chapter03
