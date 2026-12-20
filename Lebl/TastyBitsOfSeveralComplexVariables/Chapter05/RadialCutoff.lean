import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Currents
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex Set Filter MeasureTheory Metric Function
open scoped Real Topology ComplexConjugate ContDiff
variable {n : ℕ} [NeZero n] {r : ℝ} {z : E n} {U : Set (E n)} {f : E n → ℂ}

private def depth (z : E n) (r : ℝ) (x : E n) := r^(2*n) - ‖x-z‖^(2*n)

private lemma depth_smooth (z : E n) (r : ℝ) : ContDiff ℝ 1 (depth z r) := by
  unfold depth
  simp only [pow_mul]
  exact contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℂ).pow _)

private lemma slope (φ : ℝ → ℝ) {a : ℝ} {x : E n}
    (h : HasDerivAt φ a (depth z r x)) (i : Fin n) :
    db i (fun y => (φ (depth z r y) : ℂ)) x =
      -(a:ℂ) * (n * squareDist z x ^ (n-1) * (x i-z i)) := by
  have d := ((depth_smooth z r).differentiable one_ne_zero x).hasFDerivAt
  have e : (fun y => (depth z r y : ℂ)) = fun y => (r:ℂ)^(2*n) - squareDist z y ^ n := by
    funext y
    simp [depth,sq_dist,pow_mul]
  have m : db i (fun y => (φ (depth z r y) : ℂ)) x =
      (a:ℂ) * db i (fun y => (depth z r y : ℂ)) x := by
    change db i (ofRealCLM ∘ (φ ∘ depth z r)) x = (a:ℂ) * db i (ofRealCLM ∘ depth z r) x
    simp [db,Chapter04.barred,(ofRealCLM.hasFDerivAt.comp x (h.comp_hasFDerivAt x d)).fderiv,
      (ofRealCLM.hasFDerivAt.comp x d).fderiv]
    <;> ring
  rw [m,e,← db_dist z x i,← db_pow (show DifferentiableAt ℝ (squareDist z) x by
    unfold squareDist; fun_prop)]
  simp [db,Chapter04.barred,fderiv_const_sub]
  <;> ring

private lemma weighted_zero (p : 0 < r) (o : IsOpen U) (s : closedBall z r ⊆ U)
    (h : DifferentiableOn ℂ f U) (hz : f z = 0) {δ : ℝ} (q : 0 < δ) :
    (∫ x in ball z r, (Real.smoothTransition (depth z r x / δ) : ℂ) * f x) = 0 := by
  let A (t : ℝ) := Real.smoothTransition (t/δ)
  let φ (t : ℝ) := ∫ u in (0:ℝ)..t, A u
  have c : Continuous A := Real.smoothTransition.continuous.comp (continuous_id.div_const _)
  have a (t) : HasDerivAt φ (A t) t := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable _ _) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have d : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.mpr
    ⟨fun t => (a t).differentiableAt,by rwa [show deriv φ = A from funext fun t => (a t).deriv]⟩
  let ψ (x : E n) := (φ (depth z r x) : ℂ)
  let g (x) := ψ x * f x
  have zero {x} (hx : x ∉ ball z r) : depth z r x ≤ 0 :=
    sub_nonpos.mpr (pow_le_pow_left₀ p.le (not_lt.mp (mt mem_ball_iff_norm.mpr hx)) _)
  have k : tsupport g ⊆ closedBall z r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra t
    have u := zero (mt (@ball_subset_closedBall _ _ z r x) t)
    have v : φ (depth z r x) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_ge u]
      exact fun y hy => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy.2 q.le)
    exact hx (by simp [g,ψ,v])
  have smooth : ContDiff ℝ 1 ψ := ofRealCLM.contDiff.comp (d.comp (depth_smooth z r))
  have t : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact smooth.contDiffAt.mul ((analytic_euclid o h x hx).contDiffAt.restrict_scalars ℝ)
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun e => hx (s (k e)))
  have m := p158_l52_compact t ((isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport _) k) z
  let L := -(scale n : ℂ) * n
  have eq : (fun x => wedge (fun i => db i g) z x) =ᵐ[volume]
      (ball z r).indicator (fun x => L * ((A (depth z r x):ℂ) * f x)) := by
    filter_upwards [volume.ae_ne z] with x ne
    by_cases hx : x ∈ closedBall z r
    · have b := h.differentiableAt (o.mem_nhds (s hx))
      have e (i) : db i g x = -(A (depth z r x):ℂ) *
          (n * squareDist z x ^ (n-1) * (x i-z i)) * f x := by
        unfold g
        rw [db_mul (smooth.differentiable one_ne_zero x) (b.restrictScalars ℝ),
          db_holo b,mul_zero,add_zero]
        unfold ψ
        rw [slope _ (a _)]
      have u : (ball z r).indicator (fun y => L * ((A (depth z r y):ℂ) * f y)) x =
          L * ((A (depth z r x):ℂ) * f x) := by
        by_cases h' : x ∈ ball z r
        · exact indicator_of_mem h' _
        have v := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (zero h') q.le)
        simp [h',A,v]
      rw [u,wedge]
      let C := L * ((A (depth z r x):ℂ) * f x) * squareDist z x ^ (n-1) / squareDist z x ^ n
      have id (i) : (scale n:ℂ) * db i g x * raw 0 z i x =
          C * ((x i-z i) * conj (x i-z i)) := by
        unfold C L
        rw [e,raw,ofReal_zero,add_zero,pow_mul,← sq_dist]
        ring
      simp_rw [id]
      unfold C
      rw [← Finset.mul_sum,show ∑ i, (x i-z i) * conj (x i-z i) = squareDist z x from rfl,
        div_mul_eq_mul_div,mul_assoc _ (squareDist z x ^ (n-1)),← pow_succ,
        Nat.sub_add_cancel (NeZero.pos n),mul_div_cancel_right₀]
      simp [sq_dist,sub_ne_zero.mpr ne]
    have v := (notMem_tsupport_iff_eventuallyEq.mp (mt (@k x) hx)).fderiv_eq (𝕜 := ℝ)
    simp [wedge,db,Chapter04.barred,v,mt (@ball_subset_closedBall _ _ z r x) hx]
  rw [integral_congr_ae eq,integral_indicator measurableSet_ball,integral_const_mul,
    show g z = 0 by simp [g,hz],zero_eq_neg] at m
  exact (mul_eq_zero.mp m).resolve_left (by unfold L scale; simp [Real.pi_ne_zero,NeZero.ne n,Nat.factorial_ne_zero])

-- The primitive of the smoothed step kills the boundary term. In the
-- derivative its radial power cancels the entire Martinelli denominator.
theorem exercise_5_1_4_a (p : 0 < r) (o : IsOpen U)
    (s : closedBall z r ⊆ U) (h : DifferentiableOn ℂ f U) :
    f z = (volume.real (ball z r))⁻¹ • ∫ x in ball z r, f x := by
  let g (x) := f x - f z
  have j : IntegrableOn f (ball z r) := ((h.continuousOn.mono s).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have k : IntegrableOn g (ball z r) := j.sub (integrableOn_const measure_ball_lt_top.ne)
  let F (δ : ℝ) (x : E n) := (Real.smoothTransition (depth z r x / δ) : ℂ) * g x
  have lim : Tendsto (fun δ => ∫ x in ball z r, F δ x) (𝓝[>] 0) (𝓝 (∫ x in ball z r, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (Eventually.of_forall fun δ => (show Continuous (fun x => (Real.smoothTransition
        (depth z r x / δ) : ℂ)) from continuous_ofReal.comp (Real.smoothTransition.continuous.comp
          ((depth_smooth z r).continuous.div_const δ))).aestronglyMeasurable.mul k.aestronglyMeasurable)
      (Eventually.of_forall fun δ => Eventually.of_forall fun x => ?_) k.norm ?_
    · unfold F; rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have e : 0 < depth z r x := sub_pos.mpr ((pow_lt_pow_iff_left₀ (norm_nonneg _) p.le
      (by simp [NeZero.ne n] : 2*n ≠ 0)).mpr (mem_ball_iff_norm.mp hx))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)] with δ q t
    simp [F,Real.smoothTransition.one_of_one_le ((one_le_div (show 0 < δ from q)).mpr
      (show δ < depth z r x from t).le)]
  have zero : (∫ x in ball z r, g x) = 0 :=
    tendsto_nhds_unique lim (tendsto_const_nhds.congr' ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun δ q =>
      (weighted_zero p o s (h.sub_const (f z)) (sub_self _) q).symm))
  rw [show g = _ from (rfl : g = fun x => f x - f z),integral_sub j
    (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,sub_eq_zero] at zero
  rw [zero,inv_smul_smul₀ (by rw [p159_l06 z p]; positivity : volume.real (ball z r) ≠ 0)]
abbrev BallMeanViaCompactMartinelli := @exercise_5_1_4_a

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
