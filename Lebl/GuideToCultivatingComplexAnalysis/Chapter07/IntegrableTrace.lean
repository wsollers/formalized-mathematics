import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Poisson
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex MeasureTheory Chapter02 Chapter03
open scoped Real
open Real (circleAverage)
open scoped Topology Interval
variable {u : ℂ → ℝ}

private lemma integrableLift (i : CircleIntegrable u 0 1) :
    Holomorphic (schwarz 0 1 u) (ball 0 1) ∧
    EqOn (re ∘ schwarz 0 1 u) (extension 0 1 u) (ball 0 1) := by
  let K := fun z t => herglotzRieszKernel 0 z (circleMap 0 1 t)
  let g := fun t => (u (circleMap 0 1 t) : ℂ)
  let T := Icc (0 : ℝ) (2*π)
  let D := ball (0 : ℂ) 1
  have o : IsOpen D := isOpen_ball
  have j : IntervalIntegrable g volume 0 (2*π) :=
    ⟨Integrable.ofReal i.1,Integrable.ofReal i.2⟩
  have n (z) (hz : z ∈ D) (t : ℝ) :
      (circleMap 0 1 t-0)-(z-0) ≠ 0 := offCircle hz (circleMap_mem_sphere 0 zero_le_one t)
  have c : ContinuousOn (Function.uncurry K) (D ×ˢ T) := by
    unfold Function.uncurry K herglotzRieszKernel
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => n x.1 hx.1 x.2)
  have d (t) (_ : t ∈ T) : DifferentiableOn ℂ (slice K t) D := by
    intro z hz
    exact (((differentiableAt_const _).add (differentiableAt_id.sub_const (0:ℂ))).div
      ((differentiableAt_const _).sub (differentiableAt_id.sub_const 0)) (n z hz t)).differentiableWithinAt
  have k := jointDerivative o (show IsCompact T from isCompact_Icc) c d
  have prod {A : ℂ → ℝ → ℂ} (h : ContinuousOn (Function.uncurry A) (D ×ˢ T))
      {z} (hz : z ∈ D) : IntervalIntegrable (fun t => A z t * g t) volume 0 (2*π) := by
    apply j.continuousOn_mul
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hz,ht⟩)
  constructor
  · intro z hz
    obtain ⟨r,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
    obtain ⟨B,b⟩ := ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn
      (k.mono (Set.prod_mono s (Subset.rfl : T ⊆ T)))
    have sub : Ι (0:ℝ) (2*π) ⊆ T := by
      rw [uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Icc_self
    have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w t => K w t * g t) (F' := fun w t => partialZ K w t * g t)
      (bound := fun t => B * ‖g t‖) (closedBall_mem_nhds z a)
      ((o.eventually_mem hz).mono fun _ hw => (prod c hw).aestronglyMeasurable_restrict_uIoc)
      (prod c hz) (prod k hz).aestronglyMeasurable_restrict_uIoc
      (Eventually.of_forall fun t ht w hw => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (b (w,t) ⟨hw,sub ht⟩) (norm_nonneg _)))
      (j.norm.const_mul B) (Eventually.of_forall fun t ht w hw =>
        ((d t (sub ht)).differentiableAt (o.mem_nhds (s hw))).hasDerivAt.mul_const (g t))
    exact H.2.differentiableAt.const_smul ((2*π)⁻¹ : ℝ)
  intro z hz
  have J : CircleIntegrable (fun w => herglotzRieszKernel 0 z w * u w) 0 1 := prod c hz
  rw [extension,if_pos hz,Function.comp_apply,schwarz,← reCLM_apply,
    ← reCLM.circleAverage_comp_comm J]
  apply Real.circleAverage_congr_sphere
  intro w _
  simp [poissonKernel_eq_re_herglotzRieszKernel,mul_re]

private lemma traceError (i : CircleIntegrable u 0 1) {w z : ℂ} (hz : z ∈ ball 0 1)
    {δ ε : ℝ} (a : 0 < δ) (b : 0 < ε) (near : dist z w < δ/2)
    (osc : ∀ y ∈ sphere (0:ℂ) 1, dist y w < δ → dist (u y) (u w) < ε) :
    dist (extension 0 1 u z) (u w) ≤
      ε + (1-‖z‖^2)/(δ/2)^2 * circleAverage |u - fun _ => u w| 0 1 := by
  let P := poissonKernel 0 z
  let C := (1-‖z‖^2)/(δ/2)^2
  let v := u - fun _ => u w
  have nz : ‖z‖ < 1 := by simpa [mem_ball] using hz
  have pos : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have cp : 0 ≤ C := div_nonneg pos (sq_nonneg _)
  have k : ContinuousOn P (sphere 0 |(1:ℝ)|) := by rw [abs_one]; exact kernelCont hz
  have h := circleIntegrable_const (u w) 0 1
  have J : CircleIntegrable v 0 1 := i.sub h
  have A : CircleIntegrable (P • fun _ => ε) 0 1 :=
    (circleIntegrable_const ε 0 1).smul_of_continuousOn k
  have B : CircleIntegrable (C • |v|) 0 1 := J.abs.const_smul
  have mass (x : ℝ) : circleAverage (P • fun _ => x) 0 1 = x :=
    (InnerProductSpace.harmonicContOnCl_const (c := x)).circleAverage_poissonKernel_smul hz
  have eq : extension 0 1 u z - u w = circleAverage (P • v) 0 1 := by
    rw [extension,if_pos hz,show P • v = P • u - P • (fun _ => u w) by
      ext; simp [v,mul_sub],Real.circleAverage_sub (i.smul_of_continuousOn k)
        (h.smul_of_continuousOn k),mass]
  rw [Real.dist_eq,eq]
  refine Real.abs_circleAverage_le_circleAverage_abs.trans ?_
  have M : circleAverage ((P • fun _ => ε) + C • |v|) 0 1 =
      ε + C * circleAverage |v| 0 1 := by
    rw [Real.circleAverage_add A B,mass,Real.circleAverage_smul,smul_eq_mul]
  refine le_trans (Real.circleAverage_mono (J.smul_of_continuousOn k).abs (A.add B) ?_) M.le
  intro y hy
  rw [abs_one] at hy
  have e : P y = (1-‖z‖^2)/dist y z ^ 2 := by
    have Y : ‖y‖ = 1 := by simpa [mem_sphere] using hy
    simp [P,poissonKernel_def,Y,dist_eq_norm]
  have q : 0 ≤ P y := (div_nonneg pos (sq_nonneg _)).trans e.ge
  change |P y * v y| ≤ P y * ε + C * |v y|
  rw [abs_mul,abs_of_nonneg q]
  by_cases t : dist y w < δ
  · have l : |v y| ≤ ε := by simpa [v,Real.dist_eq] using (osc y hy t).le
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left l q) (mul_nonneg cp (abs_nonneg _))
  have t' : δ/2 ≤ dist y z := by linarith [dist_triangle y z w]
  have l : P y ≤ C := by
    rw [e]
    exact div_le_div_of_nonneg_left pos (by positivity) (pow_le_pow_left₀ (by positivity) t' 2)
  exact le_add_of_nonneg_of_le (mul_nonneg q b.le) (mul_le_mul_of_nonneg_right l (abs_nonneg _))

theorem p175_l50 (i : CircleIntegrable u 0 1) :
    Harmonic (extension 0 1 u) (ball 0 1) ∧
    ∀ w ∈ sphere (0:ℂ) 1, ContinuousWithinAt u (sphere 0 1) w →
      Tendsto (extension 0 1 u) (𝓝[closedBall 0 1] w) (𝓝 (u w)) := by
  obtain ⟨d,e⟩ := integrableLift i
  refine ⟨harmCongr isOpen_ball (p166_l60 isOpen_ball d).1 e,fun w hw c => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,a,l⟩ := Metric.continuousWithinAt_iff.mp c (ε/2) (half_pos he)
  let A := circleAverage |u - fun _ => u w| 0 1
  let G := fun z : ℂ => (1-‖z‖^2)/(δ/2)^2 * A
  have g : Continuous G := by unfold G; fun_prop
  have n : ‖w‖ = 1 := by simpa [mem_sphere] using hw
  have t : G w < ε/2 := by simpa [G,n] using half_pos he
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w (half_pos a)),
    g.continuousWithinAt.eventually (gt_mem_nhds t)] with z hz j h
  rcases (mem_closedBall.mp hz).eq_or_lt with m|m
  · rw [extension,if_neg (mt mem_ball.mp m.not_lt)]
    exact (l (mem_sphere.mpr m) ((mem_ball.mp j).trans (half_lt_self a))).trans (half_lt_self he)
  exact (traceError i (mem_ball.mpr m) a (half_pos he) (mem_ball.mp j)
    (fun _ hy => l hy)).trans_lt (show ε/2 + G z < ε by linarith)
abbrev IntegrablePoissonTrace := @p175_l50

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
