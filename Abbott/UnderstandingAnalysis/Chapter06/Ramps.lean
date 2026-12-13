import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
noncomputable def roll (n : ℕ) (x : ℝ) := x/(1+x^n)
noncomputable def edge (x : ℝ) := if x < 1 then x else if x = 1 then (1:ℝ)/2 else 0
noncomputable def ramp (n : ℕ) (x : ℝ) := min 1 (n*x)
noncomputable def step (x : ℝ) := if x = 0 then (0:ℝ) else 1

theorem exercise_6_2_3_a : Pointwise roll edge (Ici 0) ∧ Pointwise ramp step (Ici 0) := by
  constructor
  · intro y hy
    unfold roll edge
    rcases lt_trichotomy y 1 with p|p|p
    · simpa [p] using! (tendsto_const_nhds (x := y)).div
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ y from hy) p).const_add 1) (by norm_num)
    · subst y; norm_num
    simp only [if_neg p.not_gt,if_neg p.ne']
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop_atTop_of_one_lt p))
  intro y hy
  rcases (show 0 ≤ y from hy).eq_or_lt with e|p
  · simp [← e,ramp,step]
  simp only [step,if_neg p.ne']
  exact tendsto_const_nhds.congr' (((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually
    (eventually_ge_atTop 1)).mono fun _ h => (min_eq_left h).symm)
abbrev RayLimits := @exercise_6_2_3_a

theorem exercise_6_2_3_b : ¬ TendstoUniformlyOn roll edge atTop (Ici 0) ∧ ¬ TendstoUniformlyOn ramp step atTop (Ici 0) := by
  constructor
  · intro h
    have t := theorem_6_2_6 h (show (1:ℝ) ∈ Ici 0 from by norm_num) (Eventually.of_forall fun n =>
      (continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow n))
        (by simp)).continuousWithinAt)
    have u := t.tendsto.mono_left (nhdsWithin_mono _ (show Ioi (1:ℝ) ⊆ Ici 0 from fun y p => (show (0:ℝ) ≤ y from le_trans zero_le_one (show 1 < y from p).le)))
    have e : edge 1 = 0 := tendsto_nhds_unique u (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun y hy => by
        have p : 1 < y := hy
        simp [edge,p.not_gt,p.ne']))
    norm_num [edge] at e
  intro h
  have t := theorem_6_2_6 h (show (0:ℝ) ∈ Ici 0 by simp) (Eventually.of_forall fun n =>
    (continuous_const.min (continuous_const.mul continuous_id)).continuousWithinAt)
  have u := t.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have e : step 0 = 1 := tendsto_nhds_unique u (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun y hy => by simp [step,(show 0 < y from hy).ne']))
  norm_num [step] at e
abbrev RayJumps := @exercise_6_2_3_b

theorem exercise_6_2_3_c : TendstoUniformlyOn roll edge atTop (Ici 2) ∧ TendstoUniformlyOn ramp step atTop (Ici 2) := by
  constructor
  · apply byMajorant ((show Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2))
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro y hy
    have p : 2 ≤ y := hy
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [edge,if_neg (show ¬ y < 1 by linarith),if_neg (show y ≠ 1 by linarith),sub_zero,roll]
    rw [abs_of_pos (by positivity),pow_succ,pow_succ,one_div,inv_pow]
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) p m
    field_simp; nlinarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro y hy
  have p : 2 ≤ y := hy
  have q : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp [step,ramp,show y ≠ 0 by linarith,min_eq_left (show 1 ≤ (n:ℝ)*y by nlinarith),he]
abbrev UniformSubray := @exercise_6_2_3_c

end Abbott.UnderstandingAnalysis.Chapter06
