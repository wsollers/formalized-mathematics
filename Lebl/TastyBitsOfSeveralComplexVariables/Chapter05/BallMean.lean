import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.RadialCutoff
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Radial

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric Function
open scoped ComplexConjugate ContDiff Real Topology
variable {n : ℕ} [NeZero n] {r : ℝ} {f : E n → ℂ} {U : Set (E n)} {z : E n}

theorem p159_l149 (i j : Fin n) (ne : i ≠ j) (x : E n) :
    ∃ z ≠ x, ¬ DifferentiableAt ℂ (fun w => p157_l07 x w i) z := by
  let z := x + EuclideanSpace.single j 1
  have nz : z ≠ x := by
    intro e
    simpa [z,PiLp.single_apply] using congrArg (fun v : E n => v j) e
  refine ⟨z,nz,fun h => ?_⟩
  let Q (w : E n) := squareDist x w ^ n
  let F (w : E n) := p157_l07 x w i
  have eq : (fun w => F w * Q w) =ᶠ[𝓝 z] fun w => -prefactor n * conj (w i-x i) := by
    filter_upwards [eventually_ne_nhds nz] with w hw
    simp only [F,p157_l07,raw,Q,sq_dist,← pow_mul,norm_sub_rev x w,ofReal_zero,add_zero,
      show x i - w i = -(w i-x i) by ring,map_neg]
    field_simp [sub_ne_zero.mpr hw]
  have d : DifferentiableAt ℝ Q z := by unfold Q squareDist; fun_prop
  have a : db i (fun w => F w * Q w) z = 0 := by
    rw [db_mul (h.restrictScalars ℝ) d,db_holo h]
    simp [F,p157_l07,raw,z,PiLp.single_apply,ne,Ne.symm ne]
  have b : db i (fun w => -prefactor n * conj (w i-x i)) z = 0 := by
    simpa only [db,Chapter04.barred,eq.fderiv_eq] using a
  rw [db_mul (differentiableAt_const _) (by fun_prop),db_conj] at b
  simp [db,Chapter04.barred,prefactor,Real.pi_ne_zero,I_ne_zero,Nat.factorial_ne_zero] at b
abbrev TransverseKernelObstruction := @p159_l149

private def spin (z : E n) (t : ℂ) (x : E n) := z + t • (x-z)

private lemma spin_preserves {t : ℂ} (ht : ‖t‖ = 1) :
    (∫ x in ball z r, f (spin z t x)) = ∫ x in ball z r, f x := by
  let L : E n →ₗ[ℂ] E n := t • LinearMap.id
  have det : (L.restrictScalars ℝ).det = 1 := by
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
      ← Complex.norm_mul_self_eq_normSq]
    simp [L,LinearMap.det_smul,norm_pow,ht]
  have m : MeasurePreserving (L.restrictScalars ℝ) volume volume := by
    refine ⟨(L.restrictScalars ℝ).continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [det]; norm_num)]
    simp [det]
  have mp : MeasurePreserving (spin z t) volume volume := by
    simpa only [spin,sub_eq_add_neg,comp_def,L,LinearMap.restrictScalars_apply,
      LinearMap.smul_apply,LinearMap.id_apply] using!
      (measurePreserving_add_left volume z).comp (m.comp (measurePreserving_add_right volume (-z)))
  have e : Isometry (spin z t) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [spin,dist_eq_norm_sub,← smul_sub,ht,norm_smul]
  have p : spin z t ⁻¹' ball z r = ball z r := by
    ext x
    simp [spin,mem_ball,dist_eq_norm_sub,norm_smul,ht]
  simpa only [p] using mp.setIntegral_preimage_emb e.isClosedEmbedding.measurableEmbedding f (ball z r)

theorem exercise_5_1_4_a_rotation (p : 0 < r) (o : IsOpen U)
    (s : closedBall z r ⊆ U) (h : DifferentiableOn ℂ f U) :
    f z = (volume.real (ball z r))⁻¹ • ∫ x in ball z r, f x := by
  let F (t : ℝ) (x : E n) := f (spin z (circleMap 0 1 t) x)
  have phase (t : ℝ) : ‖circleMap 0 1 t‖ = 1 := by
    simpa [mem_sphere] using circleMap_mem_sphere (0:ℂ) zero_le_one t
  have mem (x) (hx : x ∈ closedBall z r) (t : ℂ) (ht : ‖t‖ ≤ 1) : spin z t x ∈ U := by
    apply s
    simpa [spin,mem_closedBall,dist_eq_norm_sub,norm_smul] using
      (mul_le_of_le_one_left (norm_nonneg (x-z)) ht).trans
        (show ‖x-z‖ ≤ r by simpa [mem_closedBall,dist_eq_norm_sub] using hx)
  have mean (x) (hx : x ∈ ball z r) :
      (2*π)⁻¹ • (∫ t in 0..2*π, F t x) = f z := by
    let A (t : ℂ) := spin z t x
    have d := h.comp (show Differentiable ℂ A by unfold A spin; fun_prop).differentiableOn
      (show MapsTo A (closedBall 0 1) U from fun t ht =>
        mem x (ball_subset_closedBall hx) t (mem_closedBall_zero_iff.mp ht))
    have a : DiffContOnCl ℂ (f ∘ A) (ball 0 |(1:ℝ)|) := by
      rw [abs_one]
      exact ⟨d.mono ball_subset_closedBall,d.continuousOn.mono closure_ball_subset_closedBall⟩
    exact a.circleAverage.trans (by simp [A,spin])
  have j : Integrable (uncurry F)
      ((volume.restrict (uIoc 0 (2*π))).prod (volume.restrict (ball z r))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod,← IntegrableOn]
    have c : ContinuousOn (uncurry F) (uIcc 0 (2*π) ×ˢ closedBall z r) :=
      h.continuousOn.comp (show Continuous (fun v : ℝ × E n =>
        spin z (circleMap 0 1 v.1) v.2) by unfold spin; fun_prop).continuousOn
        (fun v hv => mem _ hv.2 _ (phase v.1).le)
    exact (c.integrableOn_compact (isCompact_uIcc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono uIoc_subset_uIcc ball_subset_closedBall)
  have v : volume.real (ball z r) ≠ 0 := by rw [p159_l06 z p]; positivity
  rw [eq_inv_smul_iff₀ v,← setIntegral_const]
  calc
    _ = ∫ x in ball z r, (2*π)⁻¹ • ∫ t in 0..2*π, F t x :=
        setIntegral_congr_fun measurableSet_ball fun x hx => (mean x hx).symm
    _ = (2*π)⁻¹ • ∫ t in 0..2*π, ∫ x in ball z r, F t x := by
      rw [integral_smul,intervalIntegral_integral_swap j]
    _ = _ := by
      have eq (t) : (∫ x in ball z r, F t x) = ∫ x in ball z r, f x := spin_preserves (phase t)
      simp_rw [eq,intervalIntegral.integral_const,sub_zero,inv_smul_smul₀ Real.two_pi_pos.ne']
abbrev BallMeanByRotations := @exercise_5_1_4_a_rotation

theorem exercise_5_1_4_b (u : Chapter00.p006_l08 U) (h : DifferentiableOn ℂ f U)
    (hz : z ∈ U) (m : ∀ x ∈ U, ‖f x‖ ≤ ‖f z‖) : EqOn f (fun _ => f z) U := by
  obtain ⟨r,p,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (u.1.mem_nhds hz)
  let D := ball z r
  have eq := exercise_5_1_4_a p u.1 s h
  rw [eq_inv_smul_iff₀ (show volume.real D ≠ 0 by unfold D; rw [p159_l06 z p]; positivity)] at eq
  let g (x : E n) := ‖f z‖^2 - (f x * conj (f z)).re
  have c := h.continuousOn.mono s
  have j : IntegrableOn f D := (c.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have k : IntegrableOn g D := (integrableOn_const measure_ball_lt_top.ne).sub
    (j.mul_const (conj (f z))).re
  have nn : 0 ≤ᵐ[volume.restrict D] g := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    apply sub_nonneg.mpr
    exact (re_le_norm _).trans (by rw [norm_mul,norm_conj,sq]; gcongr; exact m x (s (ball_subset_closedBall hx)))
  have zero : ∫ x in D, g x = 0 := by
    unfold g
    erw [integral_sub (integrableOn_const (μ := volume) (s := D) (C := ‖f z‖^2) measure_ball_lt_top.ne)
      (j.mul_const (conj (f z))).re,integral_re (j.mul_const (conj (f z))),integral_mul_const (conj (f z)) f,← eq,
      setIntegral_const,Complex.real_smul,mul_assoc,(Chapter00.p006_l28 _).1]
    simp [D,← ofReal_pow]
  have e := Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae nn k).mp zero)
    isOpen_ball (show ContinuousOn g D from continuousOn_const.sub
      (Complex.continuous_re.comp_continuousOn ((c.mono ball_subset_closedBall).mul (continuousOn_const (c := conj (f z)))))) continuousOn_const
  have localEq : f =ᶠ[𝓝 z] fun _ => f z := by
    filter_upwards [ball_mem_nhds z p] with x hx
    have a := sub_eq_zero.mp (show g x = 0 from e hx)
    have b := m x (s (ball_subset_closedBall hx))
    have q := Complex.sq_norm_sub_sq_re (f x)
    have t := Complex.sq_norm_sub_sq_re (f z)
    simp only [Complex.mul_re,conj_re,conj_im] at a
    have diff : ((f x).re-(f z).re)^2 + ((f x).im-(f z).im)^2 ≤ 0 := by
      nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr b]
    apply Complex.ext <;> nlinarith [sq_nonneg ((f x).re-(f z).re),
      sq_nonneg ((f x).im-(f z).im)]
  exact (analytic_euclid u.1 h).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    u.2.isPreconnected hz localEq
abbrev MaximumFromBallMean := @exercise_5_1_4_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
