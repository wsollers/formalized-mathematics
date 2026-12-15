import Bartle.RealAnalysis.Chapter10.Fractions

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Chapter08 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {x : ℝ} {u : ℕ → ℝ → ℝ}

abbrev rootApprox (n : ℕ) (x : ℝ) := n*x/(1+n*√x)
abbrev invRoot (x : ℝ) := 1/√x
abbrev productRoot (n : ℕ) (x : ℝ) := 1/(√x*(1+x^n))
abbrev minusRoot (n : ℕ) (x : ℝ) := 1/(√x*(2-x^n))

theorem rootArea : HasG sqrt 0 1 (2/3) := by
  convert! interiorFTC (F := fun t => 2/3*√t^3) (f := sqrt) zero_lt_one (by fun_prop) (by
    intro x i; convert! ((hasDerivAt_sqrt i.1.ne').pow 3).const_mul (2/3) using 1
    have z := sqrt_pos.mpr i.1; field_simp; ring) using 1; simp

theorem rootError (n : ℕ) (h : 0 ≤ x) : √x-rootApprox n x = √x/(1+n*√x) := by
  unfold rootApprox; field_simp; nlinarith [congrArg (fun y : ℝ => (n:ℝ)*y) (sq_sqrt h)]

theorem exercise_10_4_2_a : Pointwise rootApprox sqrt (Icc 0 1) ∧ UniformLimit rootApprox sqrt (Icc 0 1) ∧
    ControlsAbs rootApprox (fun _ => 1) 0 1 ∧ Rising rootApprox 0 1 ∧ Areas rootApprox 0 1 (2/3) := by
  have T : UniformLimit rootApprox sqrt (Icc 0 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr; intro e p
    filter_upwards [eventually_gt_atTop 0,tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds p)] with n i q x j
    rw [Real.dist_eq,rootError n j.1,abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)) q
  have H n := p289_l36 zero_lt_one (f := rootApprox n) (.inr (.inl (by unfold rootApprox; fun_prop (disch := intro x _; positivity))))
  refine ⟨p242_l08 T,T,?_,?_,H,by rw [← rootArea.val zero_le_one]; exact (theorem_10_4_1 zero_lt_one H T).2⟩
  · intro n x i; have := i.1; rw [abs_of_nonneg (by unfold rootApprox; positivity)]
    exact (sub_nonneg.mp ((rootError n i.1).symm ▸ (by positivity : 0 ≤ √x/(1+n*√x)))).trans (sqrt_le_one.mpr i.2)
  intro x i n m j; have h : √x-rootApprox m x ≤ √x-rootApprox n x := by rw [rootError _ i.1,rootError _ i.1]; gcongr
  linarith

theorem unboundedRoot (H : ∀ x ∈ Ioc (0:ℝ) 1, invRoot x/2 ≤ u 1 x) :
    ¬ ∃ M, ControlsAbs u (fun _ => M) 0 1 := by
  rintro ⟨M,B⟩; let K := 2*|M|+2; have p : 1 ≤ K := by unfold K; linarith [abs_nonneg M]
  have q : 0 < K := zero_lt_one.trans_le p
  have i : (K⁻¹)^2 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ p)⟩
  have W := H _ i; rw [invRoot,sqrt_sq (by positivity),one_div,inv_inv] at W
  have V := B 1 _ (Ioc_subset_Icc_self i); unfold K at W V; linarith [le_abs_self (u 1 ((2*|M|+2)⁻¹^2)),le_abs_self M]

theorem rootControl (B : ControlsAbs u invRoot 0 1) (M : ∀ n, Measurable (u n)) : ∀ n, G (u n) 0 1 := by
  intro n; refine ((p302_l35 zero_lt_one).mpr (((p302_l35 zero_lt_one).mp rootL).mono'
    (M n).aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun x i => ?_))).1
  simpa using B n x i

theorem prodEq (n : ℕ) (x : ℝ) : productRoot n x = invRoot x*reverseRatio n x := by
  simp [productRoot,invRoot,reverseRatio,one_div,mul_comm]

theorem prodPoint (i : 0 ≤ x) : Tendsto (fun n => productRoot n x) atTop (𝓝 (invRoot x*reverseLimit x)) :=
  ((reversePoint i).const_mul _).congr (fun n => (prodEq n x).symm)

theorem exercise_10_4_2_b : Pointwise productRoot (fun x => invRoot x*reverseLimit x) (Icc 0 1) ∧
    ¬ UniformLimit productRoot (fun x => invRoot x*reverseLimit x) (Icc 0 1) ∧
    (¬ ∃ M, ControlsAbs productRoot (fun _ => M) 0 1) ∧ ControlsAbs productRoot invRoot 0 1 ∧
    G invRoot 0 1 ∧ Rising productRoot 0 1 ∧ Areas productRoot 0 1 2 := by
  have B : ControlsAbs productRoot invRoot 0 1 := by
    intro n x i; rw [prodEq,abs_mul,abs_of_nonneg (by unfold invRoot; positivity : 0 ≤ invRoot x)]
    exact mul_le_of_le_one_right (by unfold invRoot; positivity) (revBound n i.1)
  refine ⟨fun _ i => prodPoint i.1,?_,unboundedRoot ?_,B,rootL.1,?_,?_⟩
  · apply moving (by norm_num : (0:ℝ)<1/3) halfRoot; intro n i; obtain ⟨q,_,z⟩ := halfTest n i
    refine ⟨Ioo_subset_Icc_self q,?_⟩; rw [prodEq,z,reverseLimit,threshold,if_pos q.2]
    apply le_trans _ (neg_le_abs _); have j := sqrt_pos.mpr q.1
    have r : 1 ≤ invRoot (halfRoot n) := (one_le_div j).mpr (sqrt_le_one.mpr q.2.le); linarith
  · intro x i; have := sqrt_pos.mpr i.1; unfold invRoot productRoot; rw [pow_one,div_div]; apply one_div_le_one_div_of_le (by have := i.1; positivity); nlinarith [mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr i.2)]
  · intro t i m n k; dsimp only; rw [prodEq,prodEq]; exact mul_le_mul_of_nonneg_left (revUp i k) (by unfold invRoot; positivity)
  apply areaLimit zero_lt_one (rootControl B (fun n => by unfold productRoot; fun_prop)) rootL.1 B
    (show HasG invRoot 0 1 2 by unfold invRoot; simpa using example_10_1_10_a zero_lt_one)
  filter_upwards [ae_restrict_mem measurableSet_Icc,Measure.ae_ne (μ := localVol 0 1) 1] with t i j
  simpa [reverseLimit,threshold,lt_of_le_of_ne i.2 j] using prodPoint i.1

theorem exercise_10_4_2_c : Pointwise productRoot (fun x => invRoot x*reverseLimit x) (Icc 1 2) ∧
    ¬ UniformLimit productRoot (fun x => invRoot x*reverseLimit x) (Icc 1 2) ∧
    ControlsAbs productRoot (fun _ => 1) 1 2 ∧ Falling productRoot 1 2 ∧ Areas productRoot 1 2 0 := by
  have p : (1:ℝ)<2 := by norm_num
  have B : ControlsAbs productRoot (fun _ => 1) 1 2 := by
    intro n x i; have j := zero_lt_one.trans_le i.1; rw [prodEq,abs_mul]
    exact mul_le_one₀ (by rw [invRoot,abs_of_nonneg (by positivity),one_div]; exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr i.1))
      (abs_nonneg _) (revBound n j.le)
  refine ⟨fun _ i => prodPoint (zero_le_one.trans i.1),?_,B,?_,?_⟩
  · apply moving (by norm_num : (0:ℝ)<1/6) (fun n => (halfRoot n)⁻¹); intro n i
    obtain ⟨q,z,_⟩ := halfRoot_spec n i
    have h : 1 < (halfRoot n)⁻¹ := (one_lt_inv₀ q.1).mpr q.2
    have j : (halfRoot n)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ q.1]; linarith [pow_le_of_le_one q.1.le q.2.le (by omega : n ≠ 0)]
    refine ⟨⟨h.le,j⟩,?_⟩; rw [productRoot,inv_pow,z,reverseLimit,threshold,if_neg h.not_gt,if_neg h.ne']
    have H := sqrt_pos.mpr (zero_lt_one.trans h); have K := sqrt_le_sqrt j; norm_num; rw [abs_of_nonneg (sqrt_nonneg _)]; have A : 1/2 ≤ halfRoot n := by rw [inv_le_iff_one_le_mul₀ q.1] at j; linarith
    nlinarith [sq_sqrt q.1.le,sqrt_nonneg (halfRoot n),sq_nonneg (√(halfRoot n) - 1/2)]
  · intro x i m n j; have h := zero_lt_one.trans_le i.1; dsimp only; unfold productRoot; exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (add_le_add_right (pow_le_pow_right₀ i.1 j) _) (sqrt_nonneg _))
  simpa using constAreas p (L := 0) (fun n => by unfold productRoot; fun_prop (disch := intro x i; have := zero_lt_one.trans_le i.1; positivity)) B
    (fun x i => by simpa [reverseLimit,threshold,i.1.not_gt,i.1.ne'] using prodPoint (zero_lt_one.trans i.1).le)

abbrev minusLimit (x : ℝ) := if x = 1 then 1 else invRoot x/2

theorem exercise_10_4_2_d : Pointwise minusRoot minusLimit (Icc 0 1) ∧ ¬ UniformLimit minusRoot minusLimit (Icc 0 1) ∧
    (¬ ∃ M, ControlsAbs minusRoot (fun _ => M) 0 1) ∧ ControlsAbs minusRoot invRoot 0 1 ∧ G invRoot 0 1 ∧
    Falling minusRoot 0 1 ∧ Areas minusRoot 0 1 1 := by
  have Q n (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) : 1 ≤ 2-x^n := by linarith [pow_le_one₀ i.1 i.2 (n := n)]
  have E n x : minusRoot n x = invRoot x/(2-x^n) := by
    simp [minusRoot,invRoot,div_eq_mul_inv,mul_comm]
  have T : Pointwise minusRoot minusLimit (Icc 0 1) := by
    intro x i; rcases i.2.eq_or_lt with rfl|j
    · change Tendsto (fun n => minusRoot n 1) atTop (𝓝 (minusLimit 1)); norm_num [minusRoot,minusLimit,Chapter03.Lim]
    have Z := tendsto_pow_atTop_nhds_zero_of_lt_one i.1 j
    change Tendsto (fun n => minusRoot n x) atTop (𝓝 (minusLimit x))
    simpa [E,minusLimit,j.ne,Chapter03.Lim,Pi.div_def] using (tendsto_const_nhds (x := invRoot x)).div (Z.const_sub 2) (by norm_num)
  have B : ControlsAbs minusRoot invRoot 0 1 := by
    intro n x i; have z := zero_lt_one.trans_le (Q n _ i); have K : 0 ≤ invRoot x := by unfold invRoot; positivity
    rw [E,abs_of_nonneg (by positivity)]; exact div_le_self K (Q n x i)
  refine ⟨T,?_,unboundedRoot ?_,B,rootL.1,?_,?_⟩
  · apply moving (by norm_num : (0:ℝ)<1/6) halfRoot; intro n i; obtain ⟨q,z,_⟩ := halfRoot_spec n i
    refine ⟨Ioo_subset_Icc_self q,?_⟩; rw [E,z,minusLimit,if_neg q.2.ne]; apply le_trans _ (le_abs_self _)
    have r : 1 ≤ invRoot (halfRoot n) := (one_le_div (sqrt_pos.mpr q.1)).mpr (sqrt_le_one.mpr q.2.le); norm_num at * <;> linarith
  · intro x i; rw [E,pow_one]; exact div_le_div_of_nonneg_left (by unfold invRoot; positivity) (by linarith [i.2]) (by linarith [i.1])
  · intro x i m n j; dsimp only; rw [E,E]; exact div_le_div_of_nonneg_left (by unfold invRoot; positivity)
      (zero_lt_one.trans_le (Q m x i)) (by linarith [pow_le_pow_of_le_one i.1 i.2 j])
  have W : HasG (fun x => invRoot x/2) 0 1 1 := by
    convert! (example_10_1_10_a zero_lt_one).scale (1/2) using 1
    · funext; unfold invRoot; ring
    norm_num
  apply areaLimit zero_lt_one (rootControl B (fun n => by unfold minusRoot; fun_prop)) rootL.1 B W
  filter_upwards [ae_restrict_mem measurableSet_Icc,Measure.ae_ne (μ := localVol 0 1) 1] with x i j
  have V : Tendsto (fun n => minusRoot n x) atTop (𝓝 (minusLimit x)) := T _ i
  simpa [minusLimit,j] using V

abbrev UniformRootApproximation := @exercise_10_4_2_a
abbrev SingularRisingThreshold := @exercise_10_4_2_b
abbrev OuterRootThreshold := @exercise_10_4_2_c
abbrev SingularFallingThreshold := @exercise_10_4_2_d

end
end Bartle.RealAnalysis.Chapter10
