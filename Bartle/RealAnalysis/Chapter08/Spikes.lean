import Bartle.RealAnalysis.Chapter08.Dini

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Chapter03 Chapter06 Chapter07 Real
variable {n : ℕ} {x : ℝ}

abbrev triangle : Family := fun n x => (n:ℝ)^2 * max 0 (min x (2/n-x))

theorem figure_8_2_1 (p : 2 ≤ n) :
    (∀ x ∈ Icc (0:ℝ) (1/n), triangle n x = (n:ℝ)^2*x) ∧
    (∀ x ∈ Icc (1/(n:ℝ)) (2/n), triangle n x = -(n:ℝ)^2*(x-2/n)) ∧
    (∀ x ≥ 2/(n:ℝ), triangle n x = 0) ∧ triangle n (1/n) = n := by
  have l (x : ℝ) (h : x ∈ Icc (0:ℝ) (1/n)) : triangle n x = (n:ℝ)^2*x := by
    rw [triangle,min_eq_left (by linarith [h.2,show 2/(n:ℝ)=2*(1/n) by ring]),max_eq_right h.1]
  refine ⟨l,fun x h => ?_,fun x h => ?_,?_⟩
  · rw [triangle,min_eq_right (by linarith [h.1,show 2/(n:ℝ)=2*(1/n) by ring]),max_eq_right (by linarith [h.2])]; ring
  · rw [triangle,max_eq_left ((min_le_right _ _).trans (by linarith)),mul_zero]
  rw [l _ (right_mem_Icc.mpr (by positivity))]; field_simp
abbrev TentPiecesAndPeak := @figure_8_2_1

lemma tentMass (p : 2 ≤ n) : HasR (triangle n) 0 1 1 := by
  obtain ⟨l,r,z,_⟩ := figure_8_2_1 p
  have t : 0 < 1/(n:ℝ) := by positivity
  have u : 1/(n:ℝ) < 2/n := by gcongr; norm_num
  have v : 2/(n:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast p)
  have L := (theorem_7_1_4_a (example_7_3_2_a t) ((n:ℝ)^2)).congr (g := triangle n)
    (fun x hx => (l x hx).symm)
  have R := (theorem_7_1_4_a ((example_7_3_2_a u).sub
    (example_7_1_3_a (2/n) _ _)) (-(n:ℝ)^2)).congr (g := triangle n) (fun x hx => (r x hx).symm)
  have m : HasR (triangle n) 0 (2/n) 1 := by
    convert joined t u L R using 1
    field_simp; ring
  rcases v.eq_or_lt with e|e
  · rw [e] at m; exact m
  have Z := (example_7_1_3_a 0 (2/n) 1).congr (g := triangle n) (fun x hx => (z x hx.1).symm)
  simpa using joined (t.trans u) e m Z

theorem example_8_2_1_c :
    (∀ n ≥ 2, ContinuousOn (triangle n) (Icc 0 1) ∧ HasR (triangle n) 0 1 1) ∧
    Pointwise triangle (fun _ => 0) (Icc 0 1) ∧ HasR (fun _ => 0) 0 1 0 ∧
    Lim (fun n => J (triangle n) 0 1) 1 ∧ (0:ℝ) ≠ 1 := by
  refine ⟨fun n p => ⟨by unfold triangle; fun_prop,tentMass p⟩,fun x hx => ?_,
    by simpa using example_7_1_3_a 0 0 1,tendsto_const_nhds.congr'
      ((eventually_ge_atTop 2).mono fun n p => (HasR.val zero_lt_one (tentMass p)).symm),zero_ne_one⟩
  apply tendsto_const_nhds.congr'
  rcases hx.1.eq_or_lt with e|e
  · subst x
    filter_upwards [eventually_ge_atTop 2] with n p
    simpa using ((figure_8_2_1 p).1 0 (left_mem_Icc.mpr (by positivity))).symm
  filter_upwards [eventually_ge_atTop 2,(exercise_3_1_4 2).eventually (gt_mem_nhds e)] with n p l
  exact ((figure_8_2_1 p).2.2.1 x l.le).symm
abbrev UnitMassEscapesPointwise := @example_8_2_1_c

theorem exercise_8_2_2 :
    (∀ n ≥ 2, ContinuousOn (triangle n) (Icc 0 1)) ∧ Pointwise triangle (fun _ => 0) (Icc 0 1) ∧
    Continuous (fun _ : ℝ => (0:ℝ)) ∧ ¬ UniformLimit triangle (fun _ => 0) (Icc 0 1) := by
  refine ⟨fun n p => (example_8_2_1_c.1 n p).1,example_8_2_1_c.2.1,continuous_const,fun h => ?_⟩
  obtain ⟨k,p,r⟩ := p241_l60.mp h 1 one_pos
  have t := r (k+1) (by omega) (1/(↑(k+1):ℝ)) ⟨by positivity,by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  rw [(figure_8_2_1 (by omega : 2 ≤ k+1)).2.2.2,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)] at t
  exact t.not_ge (by exact_mod_cast show 1 ≤ k+1 by omega)
abbrev ContinuousLimitWithoutUniformity := @exercise_8_2_2

abbrev heat : Family := fun n x => 2*n*x*exp (-(n*x^2))

theorem p246_l25 (n : ℕ) (x : ℝ) : HasDerivAt (fun y : ℝ => -exp (-(n*y^2))) (heat n x) x := by
  convert ((hasDerivAt_pow 2 x).const_mul (n:ℝ)).neg.exp.neg using 1
  all_goals first | rfl | (norm_num [heat,Pi.neg_def]; ring)
abbrev GaussianAntiderivative := @p246_l25

theorem example_8_2_1_d :
    (∀ n, HasR (heat n) 0 1 (1-exp (-(n:ℝ)))) ∧ Pointwise heat (fun _ => 0) (Icc 0 1) ∧
    Lim (fun n => J (heat n) 0 1) 1 ∧ J (fun _ => 0) 0 1 ≠ 1 := by
  have r (n : ℕ) : HasR (heat n) 0 1 (1-exp (-(n:ℝ))) := by
    have q := noExceptions (F := fun y : ℝ => -exp (-(n*y^2))) (f := heat n) zero_lt_one
      (by unfold heat; fun_prop) (fun x _ => (p246_l25 n x).hasDerivWithinAt)
    simpa [sub_eq_add_neg,add_comm] using q
  refine ⟨r,fun x hx => ?_,?_,by simp [J]⟩
  · by_cases h : x = 0
    · subst x
      change Tendsto (fun n => heat n 0) atTop (𝓝 _)
      simp [heat]
    have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (dilate (sq_pos_of_ne_zero h))).const_mul (2/x)
    rw [mul_zero] at t
    apply t.congr'
    exact Eventually.of_forall fun n => by dsimp [heat,p239_l35]; field_simp
  have t := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).const_sub 1
  rw [sub_zero] at t
  exact t.congr' (Eventually.of_forall fun n => (HasR.val zero_lt_one (r n)).symm)
abbrev GaussianMassDiscrepancy := @example_8_2_1_d

abbrev needle : Family := fun n x => n*x/(1+n*x^2)
theorem hint_8_2_8 (p : 1 ≤ n) : needle n (1/√n) = √n/2 := by
  have q := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  unfold needle; field_simp; nlinarith [congrArg (fun y : ℝ => y*√n) q]
abbrev NeedleAtReciprocalRoot := @hint_8_2_8

theorem exercise_8_2_8 : (∀ n ≥ 1, B (needle n) (Ici 0)) ∧
    Pointwise needle (fun x => 1/x) (Ici 0) ∧ ¬ B (fun x => 1/x) (Ici 0) ∧
    ¬ UniformLimit needle (fun x => 1/x) (Ici 0) := by
  have b (n : ℕ) (p : 1 ≤ n) : B (needle n) (Ici 0) := by
    refine ⟨n,by positivity,fun x hx => ?_⟩
    have h : 0 ≤ x := hx
    have l : (1:ℝ) ≤ n := by exact_mod_cast p
    rw [needle,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg x),sq_nonneg (x-1)]
  have u : ¬ B (fun x => 1/x) (Ici 0) := by
    rintro ⟨M,p,r⟩
    have h := r (1/(M+1)) (mem_Ici.mpr (by positivity))
    simp [abs_of_pos (by positivity : 0 < M+1)] at h
    linarith
  refine ⟨b,fun x hx => ?_,u,fun h => u (boundedLimit h b)⟩
  by_cases h : x = 0
  · subst x
    change Tendsto (fun n => needle n 0) atTop (𝓝 _)
    simp [needle]
  have t := (tendsto_const_nhds (x := x)).div (example_3_1_6_a.add_const (x^2))
    (by simp [h])
  rw [zero_add,show x/x^2 = 1/x by field_simp] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n p
  dsimp [p239_l35,needle]; field_simp
abbrev BoundedNeedlesUnboundedLimit := @exercise_8_2_8

theorem exercise_8_2_9 :
    let F : Family := fun n x => x^n/n
    let G : Family := fun n x => x^(n-1)
    (∀ n ≥ 1, ∀ x, HasDerivAt (F n) (G n x) x) ∧ UniformLimit F (fun _ => 0) (Icc 0 1) ∧
      (∀ x : ℝ, HasDerivAt (fun _ => (0:ℝ)) 0 x) ∧ Pointwise G tip (Icc 0 1) ∧ tip 1 ≠ 0 := by
  refine ⟨fun n p x => ?_,majorize example_3_1_6_a ?_,fun x => hasDerivAt_const x 0,
    fun x hx => ?_,by simp [tip]⟩
  · convert (hasDerivAt_pow n x).div_const (n:ℝ) using 1 <;> first | rfl | field_simp
  · exact Eventually.of_forall fun n x hx => by
      rw [sub_zero,abs_div,abs_of_nonneg (pow_nonneg hx.1 _),abs_of_nonneg (Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (by positivity)
  exact (example_8_2_1_a.2.1 x hx).comp (tendsto_atTop.2 fun m =>
    (eventually_ge_atTop (m+1)).mono fun i hi => by omega)
abbrev DifferentDerivativeLimitAtOne := @exercise_8_2_9

theorem exercise_8_2_10 :
    let F : Family := fun n x => zoom damping n x/n
    let G : Family := fun n x => -zoom damping n x
    (∀ n ≥ 1, ∀ x, HasDerivAt (F n) (G n x) x) ∧ UniformLimit F (fun _ => 0) (Ici 0) ∧
    Pointwise G (-origin) (Ici 0) ∧ ¬ UniformLimit G (-origin) (Ici 0) ∧
    HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 (Ici 0) 0 ∧ (-origin) 0 ≠ 0 := by
  refine ⟨fun n p x => ?_,majorize example_3_1_6_a ?_,
    fun x hx => (exercise_8_1_7 x hx).neg,?_,(hasDerivAt_const _ _).hasDerivWithinAt,by simp [origin]⟩
  · convert (((hasDerivAt_id' x).const_mul (n:ℝ)).neg.exp.div_const (n:ℝ)) using 1
    all_goals first | rfl | (simp [zoom,damping,Pi.neg_def]; field_simp)
  · exact Eventually.of_forall fun n x hx => by
      rw [sub_zero,abs_div,abs_of_pos (exp_pos _),abs_of_nonneg (Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (by positivity) hx))) (by positivity)
  intro h
  apply (exercise_8_1_17 one_pos).2
  simpa [Pi.neg_def] using h.neg
abbrev DifferentDerivativeLimitAtZero := @exercise_8_2_10

end
end Bartle.RealAnalysis.Chapter08
