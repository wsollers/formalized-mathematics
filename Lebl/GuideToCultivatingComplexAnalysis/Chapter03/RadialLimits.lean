import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Metric Filter Complex MeasureTheory
open scoped Real
open scoped Topology ComplexConjugate

private abbrev Rim := sphere (0 : ℂ) 1
private def point (t : ℝ) : Rim :=
  ⟨circleMap 0 1 t, circleMap_mem_sphere 0 zero_le_one t⟩

private lemma pointCont : Continuous point :=
  (continuous_circleMap 0 1).subtype_mk _

private def gap (n : ℕ) := Real.exp (-(n:ℝ))
private def radial (n : ℕ) : ℂ := ↑(1 - gap n)

private lemma gapPos (n) : 0 < gap n := Real.exp_pos _
private lemma gapSmall (n) : gap n ≤ 1 := Real.exp_le_one_iff.mpr (by simp)

private lemma radialInside (n) : radial n ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,radial,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (gapSmall n))]
  linarith [gapPos n]

private lemma rimNorm (w : Rim) : ‖(w:ℂ)‖ = 1 := by
  simpa [mem_sphere] using w.property

private def density (n : ℕ) (w : Rim) := (w:ℂ)*I/((w:ℂ)-radial n)

private lemma sep (n : ℕ) (w : Rim) : (w:ℂ)-radial n ≠ 0 := by
  intro h
  have v := mem_ball_zero_iff.mp (radialInside n)
  rw [← sub_eq_zero.mp h,rimNorm] at v
  exact lt_irrefl _ v

private lemma densityCont (n) : Continuous (density n) :=
  (continuous_subtype_val.mul continuous_const).div
    (continuous_subtype_val.sub continuous_const) (sep n)

private lemma densityNorm (n) (w : Rim) :
    ‖density n w‖ = 1/‖(w:ℂ)-radial n‖ := by
  rw [density,norm_div,norm_mul,rimNorm,norm_I,one_mul]

private lemma densityPos (n) (w : Rim) : 0 < ‖density n w‖ := by
  rw [densityNorm]
  exact one_div_pos.mpr (norm_pos_iff.mpr (sep n w))

private def pairing (n : ℕ) : C(Rim,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ t in (0:ℝ)..2*π, density n (point t) * f (point t)
  map_add' f g := by
    simp only [ContinuousMap.add_apply,mul_add]
    exact intervalIntegral.integral_add
      (((densityCont n).mul f.continuous).comp pointCont |>.intervalIntegrable _ _)
      (((densityCont n).mul g.continuous).comp pointCont |>.intervalIntegrable _ _)
  map_smul' a f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _; ring

private def functional (n : ℕ) : C(Rim,ℂ) →L[ℂ] ℂ :=
  (pairing n).mkContinuous (‖(⟨density n,densityCont n⟩ : C(Rim,ℂ))‖ * |2*π-0|) (by
    intro f
    let k : C(Rim,ℂ) := ⟨density n,densityCont n⟩
    change ‖∫ t in (0:ℝ)..2*π, k (point t) * f (point t)‖ ≤ _
    rw [mul_right_comm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [norm_mul]
    exact mul_le_mul (k.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

-- The phase test attains the integral of the absolute value of the kernel.
private lemma lower (n : ℕ) : (n:ℝ)/3 ≤ ‖functional n‖ := by
  let K := fun t => ‖density n (point t)‖
  have c : Continuous K := ((densityCont n).comp pointCont).norm
  let u : C(Rim,ℂ) := ⟨fun w => conj (density n w) / (‖density n w‖:ℂ),
    (continuous_conj.comp (densityCont n)).div (continuous_ofReal.comp (densityCont n).norm)
      (fun w => ofReal_ne_zero.mpr (densityPos n w).ne')⟩
  have b : ‖u‖ ≤ 1 := by
    apply (u.norm_le zero_le_one).mpr
    intro w
    simp [u,norm_div,(densityPos n w).ne']
  have e : functional n u = ↑(∫ t in (0:ℝ)..2*π, K t) := by
    change (∫ t in (0:ℝ)..2*π, density n (point t) * u (point t)) = _
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t _
    change density n (point t) * (conj (density n (point t)) /
      (‖density n (point t)‖:ℂ)) = (‖density n (point t)‖:ℂ)
    rw [← mul_div_assoc,mul_conj',sq,mul_div_cancel_right₀ _
      (ofReal_ne_zero.mpr (densityPos n (point t)).ne')]
  have l : (n:ℝ)/3 = ∫ t in gap n..1, (1/t)/3 := by
    rw [intervalIntegral.integral_div,integral_one_div_of_pos (gapPos n) one_pos]
    simp [gap,Real.log_inv]
  rw [l]
  calc
    _ ≤ ∫ t in gap n..1, K t := by
      refine intervalIntegral.integral_mono_on (gapSmall n) ?_ (c.intervalIntegrable _ _) ?_
      · exact ContinuousOn.intervalIntegrable_of_Icc (gapSmall n)
          ((continuousOn_const.div continuousOn_id (fun _ ht =>
            ((gapPos n).trans_le ht.1).ne')).div_const _)
      intro t ht
      have p := (gapPos n).trans_le ht.1
      have a : ‖(point t:ℂ)-1‖ ≤ 2*t := by
        have v : ‖(t:ℂ)*I‖ = t := by simp [abs_of_pos p]
        simpa [point,circleMap_zero,v,abs_of_pos p] using norm_exp_sub_one_le (v.trans_le ht.2)
      have j : ‖1-radial n‖ = gap n := by
        rw [radial,ofReal_sub,ofReal_one,sub_sub_cancel,norm_real,Real.norm_eq_abs,
          abs_of_pos (gapPos n)]
      rw [show K t = _ from densityNorm n (point t),div_div]
      apply one_div_le_one_div_of_le (norm_pos_iff.mpr (sep _ _))
      have triangle := dist_triangle (point t:ℂ) 1 (radial n)
      simp only [dist_eq_norm] at triangle
      linarith [ht.1]
    _ ≤ ∫ t in (0:ℝ)..2*π, K t :=
      intervalIntegral.integral_mono_interval (gapPos n).le (gapSmall n)
        (by linarith [Real.pi_gt_three]) (Eventually.of_forall fun _ => norm_nonneg _)
        (c.intervalIntegrable _ _)
    _ ≤ ‖functional n u‖ := by rw [e,norm_real,Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖functional n‖ := ((functional n).le_opNorm u).trans
      (mul_le_of_le_one_right (norm_nonneg _) b)

theorem p083_l14 : ∃ f : ℂ → ℂ, ContinuousOn f (sphere 0 1) ∧
    ¬∃ z, Tendsto (transform 0 1 f) (𝓝[ball 0 1] 1) (𝓝 z) := by
  classical
  by_contra! h
  have t : Tendsto radial atTop (𝓝[ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall radialInside⟩
    have j : Tendsto gap atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    unfold radial
    simpa [Function.comp_def] using!
      (continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x := (1:ℝ))).sub j)
  have bounded (F : C(Rim,ℂ)) : ∃ B, ∀ n, ‖functional n F‖ ≤ B := by
    let f := fun w : ℂ => if hw : w ∈ Rim then F ⟨w,hw⟩ else 0
    have k : ContinuousOn f Rim := by
      rw [continuousOn_iff_continuous_restrict]
      exact F.continuous.congr fun w => by simp [Set.restrict,f,w.property]
    obtain ⟨z,hz⟩ := h f k
    have j : Tendsto (fun n => functional n F) atTop (𝓝 (τ*z)) := by
      refine ((hz.comp t).const_mul τ).congr' (Eventually.of_forall fun n => ?_)
      change τ * transform 0 1 f (radial n) = ∫ t in (0:ℝ)..2*π, density n (point t)*F (point t)
      rw [transform,← mul_assoc,mul_inv_cancel₀ tau_ne,one_mul,circleIntegral]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only; rw [deriv_circleMap,smul_eq_mul,show f (circleMap 0 1 s) = F (point s) by
        simp [f,point,Rim,circleMap_mem_sphere _ zero_le_one]]
      unfold density point
      ring
    obtain ⟨B,b⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ j)
    exact ⟨B,fun n => b _ (mem_range_self n)⟩
  obtain ⟨B,b⟩ := banach_steinhaus bounded
  obtain ⟨n,hn⟩ := exists_nat_gt (3*B)
  linarith [lower n,b n]
abbrev MissingBoundaryLimit := p083_l14

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
