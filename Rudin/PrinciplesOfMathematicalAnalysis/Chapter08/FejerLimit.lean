import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Fejer

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

theorem helper_fejer_error {g : ℝ → ℂ} {z : ℂ} {ε B δ : ℝ}
    (I : IntervalIntegrable g volume (-π) π)
    (p : 0 < ε) (D : 0 < δ) (H : 0 < B)
    (M : ∀ t, |t| ≤ π → ‖g t-z‖ ≤ B)
    (L : ∀ t, t ≠ 0 → |t| < δ → ‖g t-z‖ ≤ ε) (N : ℕ) :
    ‖(∫ t in -π..π, g t*FejerKernel N t)/(2*π:ℂ)-z‖ ≤
      ε + B*(2/(1-cos δ)/(N+1)) := by
  let K := FejerKernel N
  let r := B*(2/(1-cos δ)/(N+1))
  have A : 0 ≤ r := by
    have := sub_nonneg.mpr (cos_le_one δ)
    unfold r
    positivity
  have C := helper_fejer_cont N
  have J : Continuous (fun t => (K t:ℂ)) := Complex.continuous_ofReal.comp C
  have F : (∫ t in -π..π, g t*FejerKernel N t)/(2*π:ℂ)-z =
      (∫ t in -π..π, (g t-z)*K t)/(2*π:ℂ) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (I.mul_continuousOn J.continuousOn)
      ((show Continuous (fun t => z*(K t:ℂ)) from continuous_const.mul J).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,exercise_8_15_mass]
    push_cast
    field_simp
    rfl
  rw [F,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pi_pos,div_le_iff₀ two_pi_pos]
  have G : Continuous (fun t => ε*K t) := continuous_const.mul C
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (by linarith [pi_pos])
    (g := fun t => ε*K t + r) ?_ ((G.add continuous_const).intervalIntegrable _ _)) ?_
  · filter_upwards [volume.ae_ne (0:ℝ)] with t ht u
    have W := exercise_8_15_nonneg N t
    change 0 ≤ K t at W
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg W]
    by_cases Q : |t| < δ
    · exact (mul_le_mul_of_nonneg_right (L t ht Q) W).trans (le_add_of_nonneg_right A)
    have V : |t| ≤ π := abs_le.mpr ⟨u.1.le,u.2⟩
    exact (mul_le_mul (M t V) (exercise_8_15_tail N D (le_of_not_gt Q) V) W H.le).trans
      (le_add_of_nonneg_left (mul_nonneg p.le W))
  · rw [intervalIntegral.integral_add (G.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,exercise_8_15_mass,intervalIntegral.integral_const,
      smul_eq_mul]
    unfold r
    exact le_of_eq (by ring)
noncomputable abbrev FejerErrorEstimate := @helper_fejer_error

theorem helper_fejer_tail_limit (B δ : ℝ) :
    Tendsto (fun N : ℕ => B*(2/(1-cos δ)/(N+1))) atTop (𝓝 0) := by
  have T : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using
    (tendsto_const_nhds.div_atTop T (a := 2/(1-cos δ))).const_mul B
noncomputable abbrev FejerTailConvergence := @helper_fejer_tail_limit

theorem exercise_8_15 {f : ℝ → ℂ} (C : Continuous f) (P : Function.Periodic f (2*π)) :
    TendstoUniformlyOn (FejerMean f) f atTop (Icc (-π) π) := by
  let s := Icc (-(2*π)) (2*π)
  have K : IsCompact s := isCompact_Icc
  obtain ⟨B,M⟩ := K.exists_bound_of_continuousOn C.continuousOn
  have U := K.uniformContinuousOn_of_continuous C.continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε p => ?_
  obtain ⟨δ,D,L⟩ := Metric.uniformContinuousOn_iff.mp U (ε/2) (half_pos p)
  obtain ⟨δ,D,q,L⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ π ∧ ∀ a ∈ s, ∀ b ∈ s, dist a b < d → dist (f a) (f b) < ε/2 :=
    ⟨min δ π,lt_min D pi_pos,min_le_right _ _,fun a ha b hb h => L a ha b hb (h.trans_le (min_le_left _ _))⟩
  filter_upwards [(helper_fejer_tail_limit (2*|B|+1) δ).eventually
    (gt_mem_nhds (half_pos p))] with N h
  intro x hx
  have I := (show Continuous (fun t => f (x-t)) by fun_prop).intervalIntegrable (-π) π (μ := volume)
  have A : x ∈ s := ⟨by linarith [hx.1,pi_pos],by linarith [hx.2,pi_pos]⟩
  rw [dist_comm,dist_eq_norm,exercise_8_15_convolution ⟨P,C.intervalIntegrable _ _⟩ x I]
  have H : 0 < 2*|B|+1 := by positivity
  have X (t : ℝ) (ht : |t| ≤ π) : x-t ∈ s := by
    obtain ⟨a,b⟩ := abs_le.mp ht
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine lt_of_le_of_lt (helper_fejer_error I (half_pos p) D H ?_ ?_ N) (by linarith)
  · intro t ht
    exact (norm_sub_le _ _).trans (by linarith [M _ (X t ht),M _ A,le_abs_self B])
  · intro t _ ht
    rw [← dist_eq_norm]
    exact (L _ (X t (ht.le.trans q)) _ A (by simpa [Real.dist_eq] using ht)).le
noncomputable abbrev FejerUniform := @exercise_8_15

theorem helper_fejer_even (N : ℕ) (t : ℝ) : FejerKernel N (-t) = FejerKernel N t := by
  simp [FejerKernel,exercise_8_15_kernel,CosineKernel,helper_cosine_sum]
noncomputable abbrev FejerEven := @helper_fejer_even

theorem exercise_8_16 {f : ℝ → ℂ} (P : Function.Periodic f (2*π))
    (C : AEMeasurable f volume) {B : ℝ} (D : ∀ y, ‖f y‖ ≤ B)
    {x : ℝ} {a b : ℂ} (L : Tendsto (fun t => f (x-t)) (𝓝[>] 0) (𝓝 a))
    (R : Tendsto (fun t => f (x+t)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun N => FejerMean f N x) atTop (𝓝 ((a+b)/2)) := by
  let g := fun t => (f (x-t) + f (x+t))/2
  let z := (a+b)/2
  have A : IntervalIntegrable (fun t => f (x-t)) volume (-π) π :=
    helper_bounded_interval (C.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving) (fun _ => D _)
  have F : IntervalIntegrable (fun t => f (x+t)) volume (-π) π :=
    helper_bounded_interval (C.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume x).quasiMeasurePreserving) (fun _ => D _)
  have I : IntervalIntegrable g volume (-π) π := (A.add F).div_const 2
  have E (N : ℕ) : FejerMean f N x = (∫ t in -π..π, g t*FejerKernel N t)/(2*π:ℂ) := by
    rw [exercise_8_15_convolution ⟨P,helper_bounded_interval C D⟩ x A]
    have J := intervalIntegral.integral_comp_neg (a := -π) (b := π)
      (fun t => f (x-t)*(FejerKernel N t:ℂ))
    simp only [sub_neg_eq_add,helper_fejer_even,neg_neg] at J
    have K : ContinuousOn (fun t => (FejerKernel N t:ℂ)) (uIcc (-π) π) :=
      (Complex.continuous_ofReal.comp (helper_fejer_cont N)).continuousOn
    unfold g
    simp_rw [div_mul_eq_mul_div,add_mul]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (A.mul_continuousOn K)
      (F.mul_continuousOn K),J]
    ring
  have M (t : ℝ) : ‖g t‖ ≤ B := by
    unfold g
    rw [norm_div,Complex.norm_ofNat]
    linarith [norm_add_le (f (x-t)) (f (x+t)),D (x-t),D (x+t)]
  have T : Tendsto g (𝓝[>] 0) (𝓝 z) := (L.add R).div_const 2
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨δ,d,H⟩ := Metric.tendsto_nhdsWithin_nhds.mp T (ε/2) (half_pos p)
  let W := |B|+‖z‖+1
  filter_upwards [(helper_fejer_tail_limit W δ).eventually (gt_mem_nhds (half_pos p))] with N h
  rw [dist_eq_norm,E]
  refine lt_of_le_of_lt (helper_fejer_error I (half_pos p) d (show 0 < W by unfold W; positivity)
    ?_ ?_ N) (by linarith)
  · intro t _
    exact (norm_sub_le _ _).trans (by unfold W; linarith [M t,le_abs_self B])
  · intro t ht u
    have V := H (show |t| ∈ Ioi (0:ℝ) from abs_pos.mpr ht) (by simpa [Real.dist_eq] using u)
    have G : g |t| = g t := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h]
      simp [g,sub_eq_add_neg,add_comm]
    rw [G,dist_eq_norm] at V
    exact V.le
noncomputable abbrev FejerPointwise := @exercise_8_16

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
