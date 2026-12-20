import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Montel
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Cauchy
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Radius
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex MeasureTheory Chapter01 Chapter02 Chapter03
open scoped Topology Real NNReal ENNReal
variable {U : Set ℂ} {p : ℂ} {r : ℝ} {f : ℂ → ℂ}

theorem exercise_6_2_8_hint (a : 0 < r) (s : closedBall p r ⊆ U) (d : Holomorphic f U) :
    2*π*‖f p‖^2 ≤ ∫ t in (0:ℝ)..2*π, ‖f (circleMap p r t)‖^2 := by
  have h := exercise_3_2_24 a (f := fun z => (f z)^2)
    (fun z hz => ((d z (s hz)).pow 2).differentiableWithinAt)
  have e := (inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (ofReal_ne_zero.mpr Real.pi_ne_zero))).mp h.symm
  have n := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t => (f (circleMap p r t))^2) (μ := volume) Real.two_pi_pos.le
  rw [e] at n
  simpa [norm_mul,norm_pow,Real.norm_of_nonneg Real.pi_pos.le] using n
abbrev CircleSquareEstimate := @exercise_6_2_8_hint

private lemma discIntegral (a : 0 < r) (s : closedBall p r ⊆ U) (d : Holomorphic f U) :
    volume.real (closedBall (0:ℂ) r)*‖f p‖^2 ≤ ∫ z in closedBall p r, ‖f z‖^2 := by
  let B := closedBall (0:ℂ) r
  let R := fun t : ℝ => _root_.rotation (Circle.exp t)
  let G := fun t : ℝ => fun z : ℂ => ‖f (p+R t z)‖^2
  have m (t : ℝ) (z : ℂ) (hz : z ∈ B) : p+R t z ∈ U := by
    apply s
    simpa [B,mem_closedBall,dist_eq_norm] using hz
  have ci : ContinuousOn (Function.uncurry G) (univ ×ˢ B) := by
    have c : Continuous (fun v : ℝ × ℂ => p+R v.1 v.2) := by
      simp only [R,rotation_apply,Circle.coe_exp]; fun_prop
    exact (((proposition_2_1_3 d).comp c.continuousOn (fun v hv => m _ _ hv.2)).norm.pow 2)
  have swap : (∫ t in (0:ℝ)..2*π, ∫ z in B, G t z) =
      ∫ z in B, (∫ t in (0:ℝ)..2*π, G t z) := by
    apply intervalIntegral_integral_swap
    rw [Measure.prod_restrict,uIoc_of_le Real.two_pi_pos.le]
    exact (ci.mono (Set.prod_mono (subset_univ (Icc 0 (2*π))) (Subset.refl B)) |>.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall ..))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (Subset.refl B))
  have fixed (t : ℝ) : (∫ z in B, G t z) = ∫ z in closedBall p r, ‖f z‖^2 := by
    have v := (R t).measurePreserving.setIntegral_image_emb
      (R t).toHomeomorph.isOpenEmbedding.measurableEmbedding (fun z => ‖f (p+z)‖^2) B
    have w := (measurePreserving_add_left volume p).setIntegral_image_emb
      (Homeomorph.addLeft p).isOpenEmbedding.measurableEmbedding (fun z => ‖f z‖^2) B
    have E : (fun z => p+z) '' B = closedBall p r := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩; simpa [B,mem_closedBall,dist_eq_norm] using hx
      exact fun hz => ⟨z-p,by simpa [B,mem_closedBall,dist_eq_norm] using hz,by abel⟩
    rw [E] at w
    rw [show R t '' B = B by simp [B,LinearIsometryEquiv.image_closedBall]] at v
    exact v.symm.trans w.symm
  have bound (z : ℂ) (hz : z ∈ B) : 2*π*‖f p‖^2 ≤ ∫ t in (0:ℝ)..2*π, G t z := by
    have D : Holomorphic (fun w => f (p+w*z)) (closedBall 0 1) := by
      intro w hw
      have b : p+w*z ∈ U := by
        apply s
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg z) (mem_closedBall_zero_iff.mp hw)).trans
          (mem_closedBall_zero_iff.mp hz)
      exact (d _ b).comp w (by fun_prop : DifferentiableAt ℂ (fun y => p+y*z) w)
    simpa [G,R,rotation_apply,Circle.coe_exp,circleMap] using
      exercise_6_2_8_hint one_pos (Subset.refl _) D
  have J : IntegrableOn (fun z => ∫ t in (0:ℝ)..2*π, G t z) B := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have L : Integrable (Function.uncurry G)
        ((volume.restrict (Ioc 0 (2*π))).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact (ci.mono (Set.prod_mono (subset_univ (Icc 0 (2*π))) (Subset.refl B)) |>.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall ..))).mono_set
          (Set.prod_mono Ioc_subset_Icc_self (Subset.refl B))
    exact L.integral_prod_right
  have L := setIntegral_mono_on (integrableOn_const (isCompact_closedBall (0:ℂ) r).measure_lt_top.ne)
    J measurableSet_closedBall bound
  rw [← swap] at L
  simp only [fixed,intervalIntegral.integral_const,sub_zero,setIntegral_const,smul_eq_mul] at L
  apply le_of_mul_le_mul_left _ Real.two_pi_pos
  simpa [B,mul_left_comm,mul_comm,mul_assoc] using L

def p155_l40 (U : Set ℂ) :=
  {f | Holomorphic f U ∧ IntegrableOn (fun z => ‖f z‖^2) U ∧ (∫ z in U, ‖f z‖^2) < 1}
abbrev AreaClass := p155_l40

theorem exercise_6_2_8 (o : IsOpen U) : NormalFamily (AreaClass U) U := by
  apply theorem_6_2_2 o (fun _ h => h.1)
  intro p hp
  obtain ⟨r,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  let A := volume.real (closedBall (0:ℂ) (r/2))
  have t : 0 < A := ENNReal.toReal_pos
    (measure_closedBall_pos volume _ (half_pos a)).ne'
    (isCompact_closedBall ..).measure_lt_top.ne
  refine ⟨r/2,half_pos a,(ball_subset_ball (half_lt_self a).le).trans (ball_subset_closedBall.trans s),
    Real.sqrt (1/A),by positivity,fun f hf z hz => ?_⟩
  have H : closedBall z (r/2) ⊆ U := fun w hw => s (mem_closedBall.mpr
    (by linarith [mem_ball.mp hz,mem_closedBall.mp hw,dist_triangle w z p]))
  have j := (discIntegral (half_pos a) H hf.1).trans (setIntegral_mono_set hf.2.1
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => H h))
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ t,mul_comm]
  exact j.trans hf.2.2.le
abbrev AreaBallNormal := @exercise_6_2_8

def exponentialRay := (fun c : ℝ => fun z : ℂ => exp (c*z)) '' Ici 0
def west : Set ℂ := {z | z.re < 0}

theorem exercise_6_2_9 : PlaneDomain west ∧ NormalFamily exponentialRay west ∧
    ∀ U : Set ℂ, NormalFamily exponentialRay U → U ⊆ west := by
  have o : IsOpen west := isOpen_lt continuous_re continuous_const
  have c : Convex ℝ west := convex_halfSpace_lt reCLM.isLinear 0
  refine ⟨⟨o,⟨⟨-1,by simp [west]⟩,c.isPreconnected⟩⟩,boundedNormal o ?_ (M := 1) ?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩ z _; fun_prop
  · rintro _ ⟨a,ha,rfl⟩ z hz
    rw [norm_exp,Real.exp_le_one_iff]
    simpa using (mul_nonpos_of_nonneg_of_nonpos ha (show z.re < 0 from hz).le)
  intro V n z hz
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp (n.1.mem_nhds hz)
  let w := z + ((r/2:ℝ):ℂ)
  have hw : w ∈ V := s (by
    simp [w,mem_ball,dist_eq_norm,Real.norm_of_nonneg (half_pos h).le,abs_of_pos h,half_lt_self h])
  obtain ⟨M,m,k⟩ := p154_l22 (exercise_6_2_1 n) hw
  by_contra v
  have j : 0 < w.re := by simp [w]; linarith [le_of_not_gt (show ¬z.re < 0 from v)]
  have b := k _ (mem_image_of_mem _ (show M/w.re ∈ Ici (0:ℝ) from (div_pos m j).le))
  simp [norm_exp,div_mul_cancel₀ _ j.ne'] at b
  linarith [Real.add_one_le_exp M]
abbrev LargestExponentialDomain := exercise_6_2_9

theorem exercise_6_2_10 (c : ℕ → ℂ) (a : 0 < r) {M : ℝ}
    (b : ∀ N : ℕ, ∀ z ∈ ball p r, ‖∑ n ∈ Finset.range N, Term c p z n‖ ≤ M) :
    ∀ z ∈ ball p r, ∃ w, OrderedSum (Term c p z) w := by
  intro z hz
  obtain ⟨s,h,k⟩ := exists_between (show ‖z-p‖ < r by simpa [mem_ball,dist_eq_norm] using hz)
  have t := (norm_nonneg _).trans h.le
  let w := p + (s:ℂ)
  have e : ‖w-p‖ = s := by simp [w,Real.norm_of_nonneg t]
  have hw : w ∈ ball p r := by rwa [mem_ball,dist_eq_norm,e]
  have q : ‖w-p‖ₑ ≤ Radius c := by
    apply (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound (r := ‖w-p‖₊) (M+M)
    intro n
    have l := (norm_sub_le _ _).trans (add_le_add (b (n+1) w hw) (b n w hw))
    simpa [Finset.sum_range_succ,Term,p041_l06,norm_mul,norm_pow,
      FormalMultilinearSeries.ofScalars_norm] using l
  have v : ‖z-p‖ₑ < ‖w-p‖ₑ := by
    rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,e]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _ ) |>.mpr h
  exact ⟨_,p042_l29 (absoluteInside (v.trans_le q))⟩
abbrev BoundedPartialSumsConverge := @exercise_6_2_10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
