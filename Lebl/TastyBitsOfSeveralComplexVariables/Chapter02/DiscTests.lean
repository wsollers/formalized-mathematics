import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Local
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter Metric Complex InnerProductSpace
open scoped Topology

theorem p079_l34 {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    p079_l30 r t = poissonKernel 0 (r : ℂ) (circleMap 0 1 t) / (2 * Real.pi) ∧
    p079_l30 r t =
      ((1 + (r : ℂ) * exp (t * I)) / (1 - (r : ℂ) * exp (t * I))).re / (2 * Real.pi) := by
  have d : ‖circleMap 0 1 t - (r : ℂ)‖ ^ 2 = 1 + r^2 - 2*r*Real.cos t := by
    rw [← normSq_eq_norm_sq,Complex.normSq_sub]
    simp [normSq_eq_norm_sq,norm_circleMap_zero,show circleMap 0 1 t = exp (t * I) by
      simp [circleMap],abs_of_nonneg hr]
    <;> ring
  have k : p079_l30 r t = poissonKernel 0 (r : ℂ) (circleMap 0 1 t) / (2 * Real.pi) := by
    simp [p079_l30,poissonKernel,d,norm_circleMap_zero,abs_of_nonneg hr]
  refine ⟨k,?_⟩
  have den : ‖(1 : ℂ) - r * exp (t * I)‖ ^ 2 = 1 + r^2 - 2*r*Real.cos t := by
    rw [← normSq_eq_norm_sq,Complex.normSq_sub]
    simp [normSq_eq_norm_sq,norm_mul,abs_of_nonneg hr]
    <;> ring
  have e := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0)
    (w := r * exp (t * I))) 1
  simp only [poissonKernel,sub_zero,Function.comp_apply,herglotzRieszKernel] at e
  rw [← e,den]
  simp [p079_l30,norm_mul,abs_of_nonneg hr]
abbrev AngularKernelIdentity := @p079_l34

theorem exercise_2_4_4_b {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (∫ t in -Real.pi..Real.pi, p079_l30 r t) = 1 := by
  have p : (r : ℂ) ∈ ball (0:ℂ) 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  have q := (harmonicOnNhd_const (1:ℝ) (s := closedBall (0:ℂ) 1)).circleAverage_poissonKernel_smul p
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right
      (fun t => (poissonKernel 0 (r:ℂ) • (fun _ => (1:ℝ))) (circleMap 0 1 t)),zero_add,
    show 2 * Real.pi + -Real.pi = Real.pi by ring,smul_eq_mul,← div_eq_inv_mul,
    ← intervalIntegral.integral_div] at q
  convert q using 1
  apply intervalIntegral.integral_congr
  intro t _
  simpa using (p079_l34 hr.1 t).1
abbrev PoissonUnitMass := @exercise_2_4_4_b

theorem exercise_2_4_4_c {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ t, δ ≤ |t| → |t| ≤ Real.pi → |p079_l30 r t| < ε := by
  intro ε hε
  have compact : IsCompact {t : ℝ | δ ≤ |t| ∧ |t| ≤ Real.pi} :=
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)) (fun _ h => abs_le.mp h.2)
  have k : ∀ᶠ r in 𝓝 (1:ℝ), ∀ t ∈ {t : ℝ | δ ≤ |t| ∧ |t| ≤ Real.pi}, |p079_l30 r t| < ε := by
    apply compact.eventually_forall_of_forall_eventually
    rintro t ⟨a,b⟩
    have lt := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨abs_nonneg _,b⟩ (hδ.trans_le a)
    rw [Real.cos_abs,Real.cos_zero] at lt
    have nz : 1 + (1:ℝ)^2 - 2*1*Real.cos t ≠ 0 := by linarith
    have c : ContinuousAt (fun x : ℝ × ℝ => |p079_l30 x.1 x.2|) (1,t) := by
      unfold p079_l30; fun_prop (disch := first | exact nz | positivity)
    exact c.eventually (gt_mem_nhds (by simpa [p079_l30] using hε))
  exact (k.filter_mono nhdsWithin_le_nhds).mono fun _ h t a b => h t ⟨a,b⟩
abbrev PoissonAwayFromPole := @exercise_2_4_4_c

theorem exercise_2_4_5_a_kernel {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) :
    HarmonicOnNhd (fun w => poissonKernel 0 w z) (ball 0 1) := by
  have d : DifferentiableOn ℂ (fun w => herglotzRieszKernel 0 w z) (ball 0 1) := by
    simp only [herglotzRieszKernel,sub_zero]
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) (fun w hw => sub_ne_zero.mpr ?_)
    rintro rfl
    exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
  simp only [poissonKernel_eq_re_herglotzRieszKernel,Function.comp_apply]
  exact (Chapter00.p010_l16 isOpen_ball d).1
abbrev KernelHarmonicInPole := @exercise_2_4_5_a_kernel

-- Supplied proof of Exercise 2.4.5(a). For the integrated kernel
-- use (z+w)/(z-w) = 2z/(z-w) - 1. The first term gives a Cauchy
-- integral with continuous boundary data and the second a constant.
open scoped NNReal in
theorem exercise_2_4_5_a {b : ℂ → ℝ} (continuous : ContinuousOn b (sphere 0 1)) :
    HarmonicOnNhd (p079_l43 b) (ball 0 1) := by
  let data := fun z => (b z : ℂ)
  have boundary : ContinuousOn data (sphere 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn continuous
  have integrable := boundary.circleIntegrable zero_le_one
  let cauchy := fun w : ℂ => (2 * Real.pi * I : ℂ)⁻¹ •
    (∮ z in C(0, 1), (z-w)⁻¹ • data z)
  have analytic : DifferentiableOn ℂ cauchy (ball 0 1) := by
    have series := hasFPowerSeriesOn_cauchy_integral (R := (1 : ℝ≥0)) integrable zero_lt_one
    have diff := series.differentiableOn
    rw [Metric.eball_coe] at diff
    exact diff
  let extension := fun w => (2 : ℂ) • cauchy w - Real.circleAverage data 0 1
  have harmonic := (Chapter00.p010_l16 isOpen_ball
    (show DifferentiableOn ℂ extension (ball 0 1) from
      (analytic.const_smul (2 : ℂ)).sub (differentiableOn_const _))).1
  have agrees (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      p079_l43 b w = (extension w).re := by
    have inside : ‖w‖ < 1 := by simpa using hw
    have separated (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : z - w ≠ 0 :=
      sub_ne_zero.mpr fun eq => (mem_ball.mp hw).ne (eq ▸ mem_sphere.mp hz)
    let weighted := fun z => z / (z-w) * data z
    have weightedIntegral : CircleIntegrable weighted 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        ((continuousOn_id.div (continuousOn_id.sub continuousOn_const) separated).mul boundary)
    have average : Real.circleAverage weighted 0 1 = cauchy w := by
      rw [Real.circleAverage_eq_circleIntegral one_ne_zero]
      apply congrArg ((2 * Real.pi * I : ℂ)⁻¹ • ·)
      apply circleIntegral.integral_congr zero_le_one
      intro z hz
      have nz : z ≠ 0 := by
        rintro rfl
        simp at hz
      simp only [weighted,sub_zero,smul_eq_mul,div_eq_mul_inv]
      rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
    let kernelData := (2 : ℂ) • weighted - data
    have kernelIntegral : CircleIntegrable kernelData 0 1 :=
      (weightedIntegral.const_smul (a := (2 : ℂ))).sub integrable
    have kernelAverage : Real.circleAverage kernelData 0 1 = extension w := by
      unfold kernelData extension
      rw [Real.circleAverage_sub (weightedIntegral.const_smul (a := (2 : ℂ))) integrable,
        Real.circleAverage_smul,average]
    rw [p079_l43,if_pos inside,← kernelAverage,← reCLM_apply,
      ← reCLM.circleAverage_comp_comm kernelIntegral]
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    have identity : 2 * (z / (z-w)) - 1 = (z+w)/(z-w) := by
      field_simp [separated z hz]
      ring
    have product : kernelData z = herglotzRieszKernel 0 w z * data z := by
      simp only [kernelData,weighted,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        herglotzRieszKernel,sub_zero,← identity]
      ring
    rw [Function.comp_apply,product]
    simp [poissonKernel_eq_re_herglotzRieszKernel,data]
  intro w hw
  apply (harmonicAt_congr_nhds (f₁ := p079_l43 b)
    (f₂ := fun z => (extension z).re) ?_).mpr (harmonic w hw)
  filter_upwards [isOpen_ball.mem_nhds hw] with z hz
  exact agrees z hz
abbrev PoissonIntegralHarmonic := @exercise_2_4_5_a

-- Measure the angle t from the chosen boundary point p. This leaves
-- the same angular kernel for every p on the unit circle.
private lemma radialPoissonIntegral (b : ℂ → ℝ) {p : ℂ} (hp : ‖p‖ = 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    p079_l43 b (r • p) =
      ∫ t in -Real.pi..Real.pi, p079_l30 r t * b (circleMap 0 1 t * p) := by
  have inside : ‖r • p‖ < 1 := by simpa [norm_smul,hp,abs_of_nonneg hr.1] using hr.2
  have angle (t : ℝ) :
      circleMap 0 1 (t + p.arg) = circleMap 0 1 t * p := by
    have polar := norm_mul_exp_arg_mul_I p
    rw [hp,ofReal_one,one_mul] at polar
    simp [circleMap,add_mul,exp_add,polar]
  have rotation (z : ℂ) : poissonKernel 0 (r • p) (z*p) = poissonKernel 0 (r : ℂ) z := by
    rw [← Complex.coe_smul,smul_eq_mul]
    simp [poissonKernel,← sub_mul,hp]
  let integrand := fun t => (poissonKernel 0 (r • p) • b) (circleMap 0 1 (t + p.arg))
  rw [p079_l43,if_pos inside,Real.circleAverage_eq_integral_add (-Real.pi + p.arg)]
  have shift : (fun t => (poissonKernel 0 (r • p) • b)
      (circleMap 0 1 (t + (-Real.pi + p.arg)))) = fun t => integrand (t + -Real.pi) := by
    funext t
    simp only [integrand,add_assoc]
  rw [shift,intervalIntegral.integral_comp_add_right integrand,zero_add,
    show 2 * Real.pi + -Real.pi = Real.pi by ring,smul_eq_mul,← div_eq_inv_mul,
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [integrand,angle,Pi.mul_apply,smul_eq_mul,rotation,(p079_l34 hr.1 t).1]
  ring

private lemma angularKernelContinuous {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous (p079_l30 r) := by
  have positive (t : ℝ) : 0 < 1 + r^2 - 2*r*Real.cos t := by
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr (Real.cos_le_one t)),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2.ne)]
  unfold p079_l30
  fun_prop (disch := intro t; exact (positive t).ne')

theorem exercise_2_4_5_b {b : ℂ → ℝ} (continuous : ContinuousOn b (sphere 0 1)) :
    ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ p ∈ sphere (0 : ℂ) 1,
      |p079_l43 b (r • p) - b p| < ε := by
  intro ε positive
  have compact := isCompact_sphere (0 : ℂ) 1
  obtain ⟨M,bounded⟩ := compact.exists_bound_of_continuousOn continuous
  obtain ⟨δ,delta,small⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous continuous) (ε/3) (by positivity)
  have near : ContinuousAt (circleMap (0 : ℂ) 1) 0 := by fun_prop
  obtain ⟨η,eta,arc⟩ := Metric.continuousAt_iff.mp near δ delta
  let margin := ε / (6 * Real.pi)
  have allowance : 0 < margin := by unfold margin; positivity
  let bound := 2 * |M| + 1
  have boundPos : 0 < bound := by unfold bound; positivity
  have far := exercise_2_4_4_c eta (margin / bound) (div_pos allowance boundPos)
  filter_upwards [far,Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r away radial
  intro p hp
  have unit : ‖p‖ = 1 := by simpa using hp
  have hr : r ∈ Ico (0 : ℝ) 1 := ⟨radial.1.le,radial.2⟩
  let z := fun t => circleMap 0 1 t * p
  have onCircle (t : ℝ) : z t ∈ sphere (0 : ℂ) 1 := by
    simp [z,unit,norm_circleMap_zero]
  have values : Continuous (fun t => b (z t)) :=
    continuous.comp_continuous (by unfold z; fun_prop) onCircle
  have kernel := angularKernelContinuous hr
  let difference := fun t => p079_l30 r t * b (z t) - p079_l30 r t * b p
  let majorant := fun t => p079_l30 r t * (ε/3) + margin
  have estimate (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) :
      |difference t| ≤ majorant t := by
    have weight := exercise_2_4_4_a hr t
    unfold difference majorant
    rw [← mul_sub,abs_mul,abs_of_pos weight]
    by_cases close : |t| < η
    · -- On the short arc the boundary data are uniformly close.
      have chord : dist (z t) p < δ := by
        have distance := arc (x := t) (by simpa [Real.dist_eq] using close)
        rw [dist_eq_norm,show z t - p = (circleMap 0 1 t - 1) * p by
          unfold z; rw [sub_mul,one_mul],norm_mul,unit,mul_one]
        simpa [dist_eq_norm,circleMap] using distance
      have variation := small _ (onCircle t) _ hp chord
      rw [Real.dist_eq] at variation
      exact (mul_le_mul_of_nonneg_left variation.le weight.le).trans
        (le_add_of_nonneg_right allowance.le)
    · -- On the complementary arc the kernel itself is uniformly small.
      have tail := away t (le_of_not_gt close) (abs_le.mpr ht)
      rw [abs_of_pos weight,lt_div_iff₀ boundPos] at tail
      have size : |b (z t) - b p| ≤ bound := by
        have first := bounded _ (onCircle t)
        have second := bounded _ hp
        rw [Real.norm_eq_abs] at first second
        unfold bound
        linarith [abs_sub (b (z t)) (b p),le_abs_self M]
      exact (mul_le_mul_of_nonneg_left size weight.le).trans
        (tail.le.trans (le_add_of_nonneg_left (by positivity)))
  have ordered : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have differenceContinuous : Continuous difference :=
    (kernel.mul values).sub (kernel.mul continuous_const)
  have majorantContinuous : Continuous majorant :=
    (kernel.mul continuous_const).add continuous_const
  have integrated : |∫ t in -Real.pi..Real.pi, difference t| ≤
      ∫ t in -Real.pi..Real.pi, majorant t :=
    (intervalIntegral.abs_integral_le_integral_abs ordered).trans
      (intervalIntegral.integral_mono_on ordered
        (differenceContinuous.abs.intervalIntegrable _ _)
        (majorantContinuous.intervalIntegrable _ _) estimate)
  have error : (∫ t in -Real.pi..Real.pi, difference t) = p079_l43 b (r • p) - b p := by
    unfold difference
    rw [intervalIntegral.integral_sub (f := fun t => p079_l30 r t * b (z t))
      (g := fun t => p079_l30 r t * b p) ((kernel.mul values).intervalIntegrable _ _)
      ((kernel.mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,exercise_2_4_4_b hr,one_mul,radialPoissonIntegral b unit hr]
  rw [error] at integrated
  refine integrated.trans_lt ?_
  unfold majorant margin
  rw [intervalIntegral.integral_add (f := fun t => p079_l30 r t * (ε/3))
    (g := fun _ => ε / (6 * Real.pi)) ((kernel.mul continuous_const).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_mul_const,exercise_2_4_4_b hr,
    intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  linarith
abbrev UniformRadialPoissonLimit := @exercise_2_4_5_b

theorem exercise_2_4_5_c {b : ℂ → ℝ} (continuous : ContinuousOn b (sphere 0 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    Tendsto (p079_l43 b) (𝓝[ball 0 1] p) (𝓝 (b p)) := by
  have unit : ‖p‖ = 1 := by simpa using hp
  have nonzero : ‖p‖ ≠ 0 := by rw [unit]; norm_num
  let project := fun z : ℂ => ‖z‖⁻¹ • z
  have radial : Tendsto (fun z : ℂ => ‖z‖) (𝓝[ball 0 1] p) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [unit] using (continuous_norm.continuousAt (x := p)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ball 0 1))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change ‖z‖ < 1
      simpa using hz
  have away : ∀ᶠ z : ℂ in 𝓝[ball 0 1] p, ‖z‖ ≠ 0 :=
    (continuous_norm.continuousAt.eventually_ne nonzero).filter_mono nhdsWithin_le_nhds
  have onCircle (z : ℂ) (hz : ‖z‖ ≠ 0) : project z ∈ sphere (0 : ℂ) 1 := by
    simp [project,hz]
  -- Project to the moving endpoint of the radius through z. The
  -- uniform estimate from part (b) allows this endpoint to vary.
  have projection : Tendsto project (𝓝[ball 0 1] p) (𝓝[sphere 0 1] p) := by
    have atPoint : ContinuousAt project p :=
      (continuous_norm.continuousAt.inv₀ nonzero).smul continuousAt_id
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,away.mono onCircle⟩
    have fixed : project p = p := by simp [project,unit]
    simpa only [fixed] using atPoint.tendsto.mono_left (nhdsWithin_le_nhds (s := ball 0 1))
  have trace : Tendsto (fun z => b (project z)) (𝓝[ball 0 1] p) (𝓝 (b p)) :=
    (continuous p hp).tendsto.comp projection
  refine Metric.tendsto_nhds.mpr fun ε positive => ?_
  have half := half_pos positive
  filter_upwards [radial.eventually (exercise_2_4_5_b continuous (ε/2) half),
    Metric.tendsto_nhds.mp trace (ε/2) half,away] with z estimate endpoint hz
  have along := estimate (project z) (onCircle z hz)
  rw [show ‖z‖ • project z = z from smul_inv_smul₀ hz z,← Real.dist_eq] at along
  exact (dist_triangle _ (b (project z)) _).trans_lt
    ((add_lt_add along endpoint).trans_eq (add_halves ε))
abbrev PoissonBoundaryLimit := @exercise_2_4_5_c

-- The proof of Theorem 2.4.2 is distributed across Exercise 2.4.5.
-- At a boundary point, combine the limit from the open disc with
-- continuity of the given values along the circle.
theorem theorem_2_4_2 {b : ℂ → ℝ} (continuous : ContinuousOn b (sphere 0 1)) :
    p079_l27 (ball 0 1) b (p079_l43 b) := by
  have harmonic := exercise_2_4_5_a continuous
  have trace (p : ℂ) (hp : p ∈ sphere (0 : ℂ) 1) : p079_l43 b p = b p := by
    have unit : ‖p‖ = 1 := by simpa using hp
    simp [p079_l43,unit]
  refine ⟨harmonic,?_,?_⟩
  · rw [closure_ball _ one_ne_zero,← ball_union_sphere]
    intro p hp
    rcases hp with interior | boundary
    · exact (harmonic p interior).1.continuousAt.continuousWithinAt
    · apply ContinuousWithinAt.union
      · change Tendsto (p079_l43 b) (𝓝[ball 0 1] p) (𝓝 (p079_l43 b p))
        rw [trace p boundary]
        exact exercise_2_4_5_c continuous boundary
      · exact (continuous p boundary).congr_of_mem trace boundary
  · rw [frontier_ball _ one_ne_zero]
    exact fun _ hp => trace _ hp
abbrev UnitDiscDirichlet := @theorem_2_4_2

-- Transfer the boundary data to the unit circle and evaluate the
-- unit-disc extension in the coordinate w = (z-a)/r.
def discPoisson (a : ℂ) (r : ℝ) (b : ℂ → ℝ) (z : ℂ) :=
  p079_l43 (fun w => b (a + r * w)) ((z-a)/r)

theorem exercise_2_4_6 {a : ℂ} {r : ℝ} (positive : 0 < r)
    {b : ℂ → ℝ} (continuous : ContinuousOn b (sphere a r)) :
    p079_l27 (ball a r) b (discPoisson a r b) ∧
    ∀ ρ ∈ Ico (0 : ℝ) 1, ∀ p : ℂ, ‖p‖ = 1 →
      discPoisson a r b (a + r * (ρ • p)) =
        ∫ t in -Real.pi..Real.pi, p079_l30 ρ t * b (a + r * (circleMap 0 1 t * p)) := by
  let scale := fun w : ℂ => a + r * w
  let chart := fun z : ℂ => (z-a)/r
  have nonzero : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr positive.ne'
  have inverse (z : ℂ) : scale (chart z) = z := by
    unfold scale chart
    rw [mul_div_cancel₀ _ nonzero,add_sub_cancel]
  have radius (z : ℂ) : ‖chart z‖ = dist z a / r := by
    simp [chart,dist_eq_norm,abs_of_pos positive]
  have maps : MapsTo chart (ball a r) (ball 0 1) := by
    intro z hz
    rw [mem_ball,dist_zero_right,radius,div_lt_one positive]
    exact mem_ball.mp hz
  have data : ContinuousOn (b ∘ scale) (sphere 0 1) := by
    refine continuous.comp (by unfold scale; fun_prop) ?_
    intro w hw
    have unit : ‖w‖ = 1 := by simpa using hw
    simp [scale,unit,abs_of_pos positive]
  obtain ⟨harmonic,closed,trace⟩ := theorem_2_4_2 data
  have differentiable : Differentiable ℂ chart := by unfold chart; fun_prop
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · -- Compose a holomorphic function with the chart and take its real part.
    obtain ⟨F,analytic,realPart⟩ := harmonic.exists_analyticOnNhd_ball_re_eq
    intro z hz
    have localEq : (fun y => (F (chart y)).re) =ᶠ[𝓝 z] discPoisson a r b := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact realPart (maps hy)
    exact (harmonicAt_congr_nhds localEq).mp
      ((analytic _ (maps hz)).comp (differentiable.analyticAt z)).harmonicAt_re
  · exact closed.comp differentiable.continuous.continuousOn
      (maps.closure differentiable.continuous)
  · rw [frontier_ball _ positive.ne']
    rw [frontier_ball _ one_ne_zero] at trace
    intro z hz
    have boundary : chart z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere,dist_zero_right,radius,mem_sphere.mp hz,div_self positive.ne']
    change p079_l43 (b ∘ scale) (chart z) = b z
    rw [trace boundary,Function.comp_apply,inverse]
  · intro ρ radial p unit
    unfold discPoisson
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ nonzero]
    exact radialPoissonIntegral (b ∘ scale) unit radial
abbrev DiscDirichlet := @exercise_2_4_6

section MeanValue

open scoped ComplexConjugate

-- The continuous comparison argument in the hint to Exercise 2.4.8.
-- A positive interior excess survives a small quadratic perturbation.
-- At its maximum, a circle average then gives a strict contradiction.
private lemma compareContinuousMeans {a : ℂ} {r : ℝ} {f g : ℂ → ℝ}
    (cf : ContinuousOn f (closedBall a r)) (cg : ContinuousOn g (closedBall a r))
    (lower : ∀ z ρ, 0 < ρ → closedBall z ρ ⊆ ball a r → f z ≤ Real.circleAverage f z ρ)
    (upper : ∀ z ρ, 0 < ρ → closedBall z ρ ⊆ ball a r → Real.circleAverage g z ρ ≤ g z)
    (boundary : ∀ z ∈ sphere a r, f z ≤ g z) : ∀ z ∈ ball a r, f z ≤ g z := by
  intro p hp
  by_contra! excess
  let t := (f p - g p) / (r^2 + 1)
  have positive : 0 < t := div_pos (sub_pos.mpr excess) (by positivity)
  let perturbed := fun z => f z - g z + t * ‖z-a‖^2
  have continuous : ContinuousOn perturbed (closedBall a r) :=
    (cf.sub cg).add (by fun_prop)
  obtain ⟨x,hx,maximum⟩ := (isCompact_closedBall a r).exists_isMaxOn
    ⟨p,ball_subset_closedBall hp⟩ continuous
  have interior : x ∈ ball a r := by
    rcases (mem_closedBall.mp hx).eq_or_lt with edge | inside
    · have small : t * r^2 < f p - g p := calc
        _ < t * (r^2 + 1) := mul_lt_mul_of_pos_left (by linarith) positive
        _ = _ := div_mul_cancel₀ _ (by positivity)
      have atMax : perturbed p ≤ perturbed x := maximum (ball_subset_closedBall hp)
      unfold perturbed at atMax
      rw [← dist_eq_norm,← dist_eq_norm,edge] at atMax
      linarith [boundary x (mem_sphere.mpr edge),mul_nonneg positive.le (sq_nonneg (dist p a))]
    · exact mem_ball.mpr inside
  obtain ⟨ρ,radius,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_ball.mem_nhds interior)
  let affine := fun y : ℂ => f x - g x - t * (ρ^2 + 2 * (conj (x-a) * (y-x)).re)
  have harmonic : HarmonicOnNhd affine univ := by
    have analytic : Differentiable ℂ (fun y => conj (x-a) * (y-x)) := by fun_prop
    have realPart : HarmonicOnNhd (fun y => (conj (x-a) * (y-x)).re) univ :=
      (Chapter00.p010_l16 isOpen_univ analytic.differentiableOn).1
    exact (harmonicOnNhd_const (f x - g x)).sub (((harmonicOnNhd_const (ρ^2)).add
      (realPart.const_smul (c := 2))).const_smul (c := t))
  have circle : sphere x ρ ⊆ closedBall a r :=
    sphere_subset_closedBall.trans (subset.trans ball_subset_closedBall)
  have majorant (y : ℂ) (hy : y ∈ sphere x ρ) : f y ≤ g y + affine y := by
    have bound : perturbed y ≤ perturbed x := maximum (circle hy)
    have identity : ‖y-a‖^2 = ‖x-a‖^2 + (ρ^2 + 2 * (conj (x-a) * (y-x)).re) := by
      rw [← mem_sphere.mp hy,dist_eq_norm,← normSq_eq_norm_sq,
        ← normSq_eq_norm_sq,← normSq_eq_norm_sq]
      simp only [normSq_apply,sub_re,sub_im,mul_re,conj_re,conj_im]
      ring
    unfold perturbed at bound
    rw [identity] at bound
    unfold affine
    linarith
  have first := (cg.mono circle).circleIntegrable radius.le
  have second := (harmonic.continuousOn.mono (subset_univ (sphere x ρ))).circleIntegrable radius.le
  have compare := Real.circleAverage_mono ((cf.mono circle).circleIntegrable radius.le)
    (first.add second) (by rw [abs_of_pos radius]; exact majorant)
  rw [Real.circleAverage_add first second,
    ← proposition_2_4_3_i_forward harmonic radius (subset_univ _)] at compare
  simp only [affine,sub_self,mul_zero,zero_re,add_zero] at compare
  linarith [lower x ρ radius subset,upper x ρ radius subset,mul_pos positive (sq_pos_of_pos radius)]

theorem proposition_2_4_3_i {U : Set ℂ} {f : ℂ → ℝ}
    (opened : IsOpen U) (continuous : ContinuousOn f U) :
    HarmonicOnNhd f U ↔ ∀ a r, 0 < r → closedBall a r ⊆ U → f a = Real.circleAverage f a r := by
  refine ⟨fun harmonic _ _ => proposition_2_4_3_i_forward harmonic,?_⟩
  intro means p hp
  obtain ⟨r,radius,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hp)
  let g := discPoisson p r f
  have solution : p079_l27 (ball p r) f g :=
    (exercise_2_4_6 radius (continuous.mono (sphere_subset_closedBall.trans subset))).1
  obtain ⟨harmonic,closed,trace⟩ := solution
  rw [closure_ball _ radius.ne'] at closed
  rw [frontier_ball _ radius.ne'] at trace
  have same (z : ℂ) (ρ : ℝ) (positive : 0 < ρ) (inside : closedBall z ρ ⊆ ball p r) :
      f z = Real.circleAverage f z ρ :=
    means z ρ positive (inside.trans (ball_subset_closedBall.trans subset))
  have equal : f =ᶠ[𝓝 p] g := by
    filter_upwards [ball_mem_nhds p radius] with z hz
    exact le_antisymm
      (compareContinuousMeans (continuous.mono subset) closed
        (fun x ρ h s => (same x ρ h s).le)
        (fun _ _ h s => (proposition_2_4_3_i_forward harmonic h s).ge)
        (fun _ h => (trace h).ge) z hz)
      (compareContinuousMeans closed (continuous.mono subset)
        (fun _ _ h s => (proposition_2_4_3_i_forward harmonic h s).le)
        (fun x ρ h s => (same x ρ h s).ge)
        (fun _ h => (trace h).le) z hz)
  exact (harmonicAt_congr_nhds equal).mpr (harmonic p (mem_ball_self radius))
abbrev HarmonicIffCircleMean := @proposition_2_4_3_i

end MeanValue

section ExtendedMeans

open MeasureTheory

-- For each nonnegative height D, cap it at n and take the largest
-- n-Lipschitz minorant. At a boundary point lower semicontinuity
-- controls nearby heights, and the distance term controls the rest.
private lemma continuousMinorants {S : Set ℂ} (nonempty : S.Nonempty)
    (D : ℂ → EReal) (positive : ∀ x ∈ S, 0 ≤ D x)
    (lower : ∀ x ∈ S, ∀ b : ℝ, ↑b < D x → ∀ᶠ y in 𝓝[S] x, ↑b < D y) :
    ∃ d : ℕ → ℂ → ℝ, (∀ n, Continuous (d n)) ∧ (∀ n x, 0 ≤ d n x) ∧
      Monotone d ∧ (∀ n x, x ∈ S → ↑(d n x) ≤ D x) ∧
      ∀ x ∈ S, (⨆ n, ENNReal.ofReal (d n x)) = (D x).toENNReal := by
  letI : Nonempty S := nonempty.to_subtype
  let cap (n : ℕ) (y : S) := min (D y) (↑(n : ℝ) : EReal)
  have nonneg (n) (y) : 0 ≤ cap n y := le_min (positive _ y.property) (by positivity)
  have finite (n) (y) : cap n y ≠ ⊤ :=
    ((min_le_right _ _).trans_lt (EReal.coe_ne_top _).lt_top).ne
  have cast (n) (y) : (↑(cap n y).toReal : EReal) = cap n y :=
    EReal.coe_toReal (finite n y) (ne_bot_of_le_ne_bot (by simp) (nonneg n y))
  have realNonneg (n) (y) : 0 ≤ (cap n y).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [cast,EReal.coe_zero]
    exact nonneg n y
  let cone (n : ℕ) (x : ℂ) (y : S) := (cap n y).toReal + n * dist x y
  let d (n : ℕ) (x : ℂ) := ⨅ y : S, cone n x y
  have lowerBound (n) (x) (y) : 0 ≤ cone n x y :=
    add_nonneg (realNonneg _ _) (by positivity)
  have minor (n) (x) (y : S) : d n x ≤ cone n x y :=
    ciInf_le ⟨0,forall_mem_range.mpr (lowerBound n x)⟩ y
  have below (n) (x) (hx : x ∈ S) : ↑(d n x) ≤ D x := by
    have bound := minor n x ⟨x,hx⟩
    simp only [cone,dist_self,mul_zero,add_zero] at bound
    exact (EReal.coe_le_coe bound).trans ((cast n _).le.trans (min_le_left _ _))
  refine ⟨d,?_,fun n x => le_ciInf (lowerBound n x),?_,below,?_⟩
  · intro n
    have slope (x y : ℂ) : d n x - n * dist x y ≤ d n y := by
      apply le_ciInf
      intro z
      have hx := minor n x z
      unfold cone at hx ⊢
      linarith [mul_le_mul_of_nonneg_left (dist_triangle x y (z : ℂ))
        (by positivity : (0 : ℝ) ≤ n)]
    apply LipschitzWith.continuous (K := ⟨n,by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,abs_le]
    have reverse := slope y x
    rw [dist_comm y x] at reverse
    change -(n * dist x y) ≤ d n x - d n y ∧ d n x - d n y ≤ n * dist x y
    constructor <;> linarith [slope x y]
  · intro n m nm x
    apply le_ciInf
    intro y
    apply (minor n x y).trans
    apply add_le_add
    · rw [← EReal.coe_le_coe_iff,cast,cast]
      exact min_le_min le_rfl (EReal.coe_le_coe (by exact_mod_cast nm))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast nm) dist_nonneg
  · intro x hx
    refine le_antisymm (iSup_le fun n => EReal.toENNReal_le_toENNReal (below n x hx)) ?_
    by_contra! less
    obtain ⟨b,_,high,low⟩ := ENNReal.lt_iff_exists_real_btwn.mp less
    have strict : ↑b < D x := lt_of_not_ge fun h =>
      low.not_ge (EReal.toENNReal_le_toENNReal h)
    obtain ⟨r,hr,around⟩ := Metric.mem_nhdsWithin_iff.mp (lower x hx b strict)
    obtain ⟨n,large⟩ := exists_nat_gt (max b (b / r))
    have bound : b ≤ d n x := by
      apply le_ciInf
      intro y
      unfold cone
      rcases lt_or_ge (dist x y) r with close | far
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [← EReal.coe_le_coe_iff,cast]
        exact le_min (around ⟨mem_ball.mpr (by rwa [dist_comm]),y.property⟩).le
          (EReal.coe_le_coe ((le_max_left _ _).trans large.le))
      · apply le_add_of_nonneg_of_le (realNonneg n y)
        have enough := (div_le_iff₀ hr).mp ((le_max_right _ _).trans large.le)
        exact enough.trans (mul_le_mul_of_nonneg_left far (by positivity))
    exact high.not_ge ((ENNReal.ofReal_le_ofReal bound).trans
      (le_iSup (fun j => ENNReal.ofReal (d j x)) n))

-- Express the upper bounded Lebesgue mean using a continuous
-- majorant b and its nonnegative deficit b − f. Testing every real
-- lower bound t for the integral of the deficit also handles an
-- infinite deficit, when the extended mean is minus infinity.
def circleMeanAtLeast (f : ℂ → EReal) (a : ℂ) (r : ℝ) (value : EReal) : Prop :=
  ∀ b : ℂ → ℝ, ContinuousOn b (sphere a r) → (∀ z ∈ sphere a r, f z ≤ ↑(b z)) →
    ∀ t : ℝ, ENNReal.ofReal t ≤ ∫⁻ θ in Ioc 0 (2 * Real.pi),
      (↑(b (circleMap a r θ)) - f (circleMap a r θ)).toENNReal →
        value ≤ ↑(Real.circleAverage b a r - t / (2 * Real.pi))

def circleSubmean (f : ℂ → EReal) (a : ℂ) (r : ℝ) : Prop :=
  circleMeanAtLeast f a r (f a)

lemma circleSubmean.majorant {f : ℂ → EReal} {a : ℂ} {r : ℝ} (h : circleSubmean f a r)
    {b : ℂ → ℝ} (cont : ContinuousOn b (sphere a r)) (edge : ∀ z ∈ sphere a r, f z ≤ ↑(b z)) :
    f a ≤ ↑(Real.circleAverage b a r) := by
  simpa using h b cont edge 0 (by simp)

private lemma discPoissonCenter (a : ℂ) (r : ℝ) (b : ℂ → ℝ) : discPoisson a r b a = Real.circleAverage b a r := by
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  simp only [discPoisson,p079_l43,sub_self,zero_div,norm_zero,zero_lt_one,if_true]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have norm : ‖z‖ = 1 := by simpa using hz
  simp [poissonKernel,norm,add_comm]

private lemma boundaryMean {U : Set ℂ} {f : ℂ → EReal} (h : p078_l30 U f)
    {a : ℂ} {r : ℝ} (radius : 0 < r) (subset : closedBall a r ⊆ U)
    {b : ℂ → ℝ} (cont : ContinuousOn b (sphere a r)) (edge : ∀ z ∈ sphere a r, f z ≤ ↑(b z)) :
    f a ≤ ↑(Real.circleAverage b a r) := by
  obtain ⟨harmonic,continuous,trace⟩ := (exercise_2_4_6 radius cont).1
  rw [closure_ball _ radius.ne'] at continuous
  rw [frontier_ball _ radius.ne'] at trace
  rw [← discPoissonCenter]
  exact h.2.2 a r radius subset _ continuous harmonic
    (fun z hz => by rw [trace hz]; exact edge z hz) a (mem_ball_self radius)

-- The same monotone approximation works for any proposed lower
-- bound of the mean. It suffices to test continuous majorants.
lemma circleMeanAtLeast_of_majorants {f : ℂ → EReal} {a : ℂ} {r : ℝ}
    (radius : 0 < r) (upper : UpperSemicontinuousOn f (sphere a r)) {value : EReal}
    (test : ∀ b : ℂ → ℝ, ContinuousOn b (sphere a r) →
      (∀ z ∈ sphere a r, f z ≤ ↑(b z)) → value ≤ ↑(Real.circleAverage b a r)) :
    circleMeanAtLeast f a r value := by
  intro b continuous edge t ht
  by_cases infinite : value = ⊥
  · rw [infinite]
    exact bot_le
  have centre := test b continuous edge
  have realCentre := EReal.coe_toReal (centre.trans_lt (EReal.coe_ne_top _).lt_top).ne infinite
  let D (z : ℂ) := (↑(b z) : EReal) - f z
  have nonnegative (z) (hz : z ∈ sphere a r) : 0 ≤ D z :=
    (EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).mpr
      (by rw [zero_add]; exact edge z hz)
  have strict (z) (s : ℝ) : ↑s < D z ↔ f z < ↑(b z - s) := by
    unfold D
    rw [EReal.lt_sub_iff_add_lt (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
      EReal.coe_sub,EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _)),add_comm]
  have lower (z) (hz : z ∈ sphere a r) (s : ℝ) (hs : ↑s < D z) :
      ∀ᶠ y in 𝓝[sphere a r] z, ↑s < D y := by
    obtain ⟨q,hq,below⟩ := EReal.exists_between_coe_real ((strict z s).mp hs)
    have cont := (continuous.sub continuousOn_const : ContinuousOn (fun y => b y - s) _)
    filter_upwards [upper z hz _ hq,(cont z hz).eventually
      (lt_mem_nhds (EReal.coe_lt_coe_iff.mp below))] with y hy gt
    exact (strict y s).mpr (hy.trans (EReal.coe_lt_coe_iff.mpr gt))
  obtain ⟨d,cont,pos,mono,minor,limit⟩ := continuousMinorants
    ⟨_,circleMap_mem_sphere a radius.le 0⟩ D nonnegative lower
  -- Each b − dₙ is a continuous majorant on the circle.
  have major (n : ℕ) (z) (hz : z ∈ sphere a r) : f z ≤ ↑((b - d n) z) := by
    have cmp := minor n z hz
    unfold D at cmp
    rw [EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _))] at cmp
    rw [Pi.sub_apply,EReal.coe_sub,EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)),add_comm]
    exact cmp
  let length := 2 * Real.pi
  have tau : 0 < length := by unfold length; positivity
  have estimate (n : ℕ) : (∫ θ in Ioc 0 length, d n (circleMap a r θ)) ≤
      (Real.circleAverage b a r - value.toReal) * length := by
    have cmp := test _ (continuous.sub (cont n).continuousOn) (major n)
    rw [Real.circleAverage_sub (continuous.circleIntegrable radius.le)
        ((cont n).continuousOn.circleIntegrable radius.le),← realCentre,EReal.coe_le_coe_iff] at cmp
    have le : Real.circleAverage (d n) a r ≤ Real.circleAverage b a r - value.toReal := by
      linarith
    rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le tau.le] at le
    exact (div_le_iff₀ tau).mp (by rwa [div_eq_inv_mul])
  -- Monotone convergence recovers the full Lebesgue integral.
  have bound : ENNReal.ofReal t ≤
      ENNReal.ofReal ((Real.circleAverage b a r - value.toReal) * length) := by
    let F (n : ℕ) (θ : ℝ) := ENNReal.ofReal (d n (circleMap a r θ))
    have measurable (n) : Measurable (F n) :=
      (cont n |>.comp (continuous_circleMap a r)).measurable.ennreal_ofReal
    have increasing : Monotone F :=
      fun _ _ le θ => ENNReal.ofReal_le_ofReal (mono le _)
    have compare : ENNReal.ofReal t ≤ ∫⁻ θ in Ioc 0 length, ⨆ n, F n θ := by
      simp_rw [F,limit _ (circleMap_mem_sphere a radius.le _)]
      exact ht
    rw [lintegral_iSup measurable increasing] at compare
    apply compare.trans
    apply iSup_le
    intro n
    have integral : IntegrableOn (fun θ => d n (circleMap a r θ)) (Ioc 0 length) :=
      ((cont n).comp (continuous_circleMap a r)).integrableOn_Ioc
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal integral (Eventually.of_forall fun θ => pos n _)]
    exact ENNReal.ofReal_le_ofReal (estimate n)
  rw [← realCentre,EReal.coe_le_coe_iff] at centre ⊢
  have result := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sub_nonneg.mpr centre) tau.le)).mp bound
  exact le_sub_comm.mpr ((div_le_iff₀ tau).mpr result)

lemma subharmonicCircleSubmean {U : Set ℂ} {f : ℂ → EReal} (h : p078_l30 U f)
    {a : ℂ} {r : ℝ} (radius : 0 < r) (subset : closedBall a r ⊆ U) :
    circleSubmean f a r := by
  exact circleMeanAtLeast_of_majorants radius
    (h.2.1.mono (sphere_subset_closedBall.trans subset))
    (fun _ => boundaryMean h radius subset)

open scoped ComplexConjugate

-- A strict interior excess persists after a small quadratic
-- perturbation. The comparison at its maximum uses just one small
-- circle, which will also give the point-centered criterion on p. 82.
lemma comparisonOfSmallSubmeans {U : Set ℂ} {f : ℂ → EReal}
    (finite : ∀ z ∈ U, f z ≠ ⊤) (upper : UpperSemicontinuousOn f U)
    (means : ∀ x ∈ U, ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R → circleSubmean f x ρ) :
    p078_l30 U f := by
  refine ⟨finite,upper,?_⟩
  intro a r _ subset H cont harmonic edge p hp
  by_contra! excess
  obtain ⟨b,hb,below⟩ := EReal.exists_between_coe_real excess
  have gap := EReal.coe_lt_coe_iff.mp hb
  let t := (b - H p) / (r^2 + 1)
  have positive : 0 < t := div_pos (sub_pos.mpr gap) (by positivity)
  let Q := fun z => t * ‖z-a‖^2 - H z
  have continuous : ContinuousOn Q (closedBall a r) :=
    (show ContinuousOn (fun z => t * ‖z-a‖^2) (closedBall a r) by fun_prop).sub cont
  obtain ⟨x,hx,maximum⟩ := exercise_2_4_1 (isCompact_closedBall a r)
    ⟨p,ball_subset_closedBall hp⟩ (usc_translate (upper.mono subset) continuous)
  have large : ↑(t*r^2) < f x + ↑(Q x) := by
    have strict : t * r^2 < b - H p := calc
      _ < t * (r^2 + 1) := mul_lt_mul_of_pos_left (by linarith) positive
      _ = b - H p := div_mul_cancel₀ _ (by positivity)
    have bound : t * r^2 < b + Q p := by
      unfold Q
      linarith [mul_nonneg positive.le (sq_nonneg ‖p-a‖)]
    exact (EReal.coe_lt_coe_iff.mpr bound).trans_le (by
      rw [EReal.coe_add]
      exact (add_le_add below.le le_rfl).trans (maximum (ball_subset_closedBall hp)))
  have interior : x ∈ ball a r := by
    rcases (mem_closedBall.mp hx).eq_or_lt with boundary | inside
    · apply False.elim
      apply large.not_ge
      have bound := add_le_add (edge x (mem_sphere.mpr boundary)) (le_refl (↑(Q x) : EReal))
      rw [← EReal.coe_add] at bound
      apply bound.trans
      apply EReal.coe_le_coe
      unfold Q
      rw [← dist_eq_norm,boundary]
      exact le_of_eq (by ring)
    · exact mem_ball.mpr inside
  let value := (f x).toReal
  have cast : (value : EReal) = f x :=
    EReal.coe_toReal (finite x (subset hx))
      (fun e => by rw [e,EReal.bot_add] at large; exact not_lt_bot large)
  obtain ⟨R,posR,small⟩ := means x (subset hx)
  obtain ⟨s,posS,around⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds interior)
  let ρ := min (R / 2) s
  have radius : 0 < ρ := lt_min (half_pos posR) posS
  have disc : closedBall x ρ ⊆ ball a r := (closedBall_subset_closedBall (min_le_right _ _)).trans around
  let affine := fun y : ℂ => value - H x - t * (ρ^2 + 2 * (conj (x-a) * (y-x)).re)
  have realPart : HarmonicOnNhd (fun y => (conj (x-a) * (y-x)).re) univ :=
    (Chapter00.p010_l16 isOpen_univ (show DifferentiableOn ℂ (fun y => conj (x-a) * (y-x))
      univ by fun_prop)).1
  have plane : HarmonicOnNhd affine univ :=
    (harmonicOnNhd_const (value - H x)).sub (((harmonicOnNhd_const (ρ^2)).add
      (realPart.const_smul (c := 2))).const_smul (c := t))
  have major (y : ℂ) (hy : y ∈ sphere x ρ) : f y ≤ ↑((H + affine) y) := by
    have bound : f y + ↑(Q y) ≤ f x + ↑(Q x) :=
      maximum (ball_subset_closedBall (disc (sphere_subset_closedBall hy)))
    rw [← cast,← EReal.coe_add,← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)),← EReal.coe_sub] at bound
    have identity : value + Q x - Q y = (H + affine) y := by
      rw [Pi.add_apply]
      unfold Q affine
      rw [← mem_sphere.mp hy,dist_eq_norm,← normSq_eq_norm_sq,
        ← normSq_eq_norm_sq,← normSq_eq_norm_sq]
      simp only [normSq_apply,sub_re,sub_im,mul_re,conj_re,conj_im]
      ring
    rwa [identity] at bound
  have test := small ρ radius ((min_le_left _ _).trans_lt (half_lt_self posR))
  have comparison := harmonic.add (plane.mono (subset_univ _))
  have result := test.majorant
    (comparison.continuousOn.mono (sphere_subset_closedBall.trans disc)) major
  rw [← proposition_2_4_3_i_forward comparison radius disc,← cast,EReal.coe_le_coe_iff] at result
  simp only [Pi.add_apply,affine,sub_self,mul_zero,zero_re,add_zero] at result
  linarith [mul_pos positive (sq_pos_of_pos radius)]

theorem proposition_2_4_3_ii {U : Set ℂ} {f : ℂ → EReal} (opened : IsOpen U)
    (finite : ∀ z ∈ U, f z ≠ ⊤) (upper : UpperSemicontinuousOn f U) :
    p078_l30 U f ↔ ∀ a r, 0 < r → closedBall a r ⊆ U → circleSubmean f a r := by
  refine ⟨fun h _ _ => subharmonicCircleSubmean h,?_⟩
  intro means
  apply comparisonOfSmallSubmeans finite upper
  intro a ha
  obtain ⟨R,positive,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds ha)
  exact ⟨R,positive,fun r hr smaller =>
    means a r hr ((closedBall_subset_closedBall smaller.le).trans subset)⟩
abbrev SubharmonicIffCircleSubmean := @proposition_2_4_3_ii

-- For finite integrable data, bounding the deficit integral is
-- precisely the ordinary real submean inequality.
lemma realCircleSubmean {u : ℂ → ℝ} {a : ℂ} {r : ℝ} (radius : 0 < r)
    (integrable : CircleIntegrable u a r) (mean : u a ≤ Real.circleAverage u a r) :
    circleSubmean (fun z => ↑(u z)) a r := by
  intro b continuous edge t ht
  have bound (θ : ℝ) : 0 ≤ (b - u) (circleMap a r θ) :=
    sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (edge _ (circleMap_mem_sphere a radius.le θ)))
  have first := continuous.circleIntegrable radius.le
  have integral : IntegrableOn (fun θ => (b - u) (circleMap a r θ)) (Ioc 0 (2 * Real.pi)) :=
    (first.sub integrable).1
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      (fun θ => (b - u) (circleMap a r θ)) := Eventually.of_forall bound
  change ENNReal.ofReal t ≤ ∫⁻ θ in Ioc 0 (2 * Real.pi),
    ENNReal.ofReal ((b - u) (circleMap a r θ)) at ht
  rw [← ofReal_integral_eq_lintegral_ofReal integral nonneg] at ht
  have le := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae nonneg)).mp ht
  have length : 0 < 2 * Real.pi := by positivity
  have deficit : t / (2 * Real.pi) ≤ Real.circleAverage (b - u) a r := by
    rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le length.le,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left le (inv_nonneg.mpr length.le)
  rw [Real.circleAverage_sub first integrable] at deficit
  exact EReal.coe_le_coe (by linarith)

lemma realSubharmonicOfSubmeans {U : Set ℂ} (opened : IsOpen U)
    {u : ℂ → ℝ} (continuous : ContinuousOn u U)
    (means : ∀ a r, 0 < r → closedBall a r ⊆ U → u a ≤ Real.circleAverage u a r) :
    p078_l30 U (fun z => ↑(u z)) :=
  (proposition_2_4_3_ii opened (fun _ _ => EReal.coe_ne_top _)
    (continuous_coe_real_ereal.comp_continuousOn continuous).upperSemicontinuousOn).mpr
      fun a r radius subset => realCircleSubmean radius
        ((continuous.mono (sphere_subset_closedBall.trans subset)).circleIntegrable radius.le)
        (means a r radius subset)

-- Deduce (i) from (ii) as in the first hint. The two comparisons
-- against a Dirichlet replacement force equality throughout a disc.
theorem exercise_2_4_8 {U : Set ℂ} (opened : IsOpen U) :
    (∀ u : ℂ → ℝ, ContinuousOn u U → (HarmonicOnNhd u U ↔
      ∀ a r, 0 < r → closedBall a r ⊆ U → u a = Real.circleAverage u a r)) ∧
    (∀ f : ℂ → EReal, (∀ z ∈ U, f z ≠ ⊤) → UpperSemicontinuousOn f U →
      (p078_l30 U f ↔ ∀ a r, 0 < r → closedBall a r ⊆ U → circleSubmean f a r)) := by
  refine ⟨?_,fun _ => proposition_2_4_3_ii opened⟩
  intro u continuous
  refine ⟨fun harmonic => (proposition_2_4_3_i opened continuous).mp harmonic,?_⟩
  intro means
  have sub := realSubharmonicOfSubmeans opened continuous
    (fun a r hr s => (means a r hr s).le)
  have negSub : p078_l30 U (fun z => ↑((-u) z)) := by
    apply realSubharmonicOfSubmeans opened continuous.neg
    intro a r hr s
    rw [show -u = (-1 : ℝ) • u by simp,Real.circleAverage_smul,Pi.smul_apply,means a r hr s]
  intro a ha
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds ha)
  obtain ⟨harmonic,closed,trace⟩ := (exercise_2_4_6 hr
    (continuous.mono (sphere_subset_closedBall.trans s))).1
  rw [closure_ball _ hr.ne'] at closed
  rw [frontier_ball _ hr.ne'] at trace
  have same : u =ᶠ[𝓝 a] discPoisson a r u := by
    filter_upwards [ball_mem_nhds a hr] with z hz
    apply le_antisymm
    · exact EReal.coe_le_coe_iff.mp (sub.2.2 a r hr s _ closed harmonic
        (fun _ h => EReal.coe_le_coe (trace h).ge) z hz)
    · exact neg_le_neg_iff.mp (EReal.coe_le_coe_iff.mp
        (negSub.2.2 a r hr s _ closed.neg harmonic.neg
          (fun _ h => EReal.coe_le_coe (neg_le_neg (trace h).le)) z hz))
  exact (harmonicAt_congr_nhds same).mpr (harmonic a (mem_ball_self hr))
abbrev MeanCriteriaByHarmonicReplacement := @exercise_2_4_8

-- Lebl, Proposition 2.4.5. Only the radius at the point where the
-- perturbed difference reaches its maximum matters in the reverse direction.
theorem proposition_2_4_5 {U : Set ℂ} {f : ℂ → EReal} (opened : IsOpen U)
    (finite : ∀ z ∈ U, f z ≠ ⊤) (upper : UpperSemicontinuousOn f U) :
    p078_l30 U f ↔ ∀ x ∈ U, ∃ R : ℝ, 0 < R ∧ ball x R ⊆ U ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < R → circleSubmean f x ρ := by
  constructor
  · intro comparison x hx
    obtain ⟨R,positive,subset⟩ := Metric.mem_nhds_iff.mp (opened.mem_nhds hx)
    exact ⟨R,positive,subset,fun r hr smaller =>
      (proposition_2_4_3_ii opened finite upper).mp comparison x r hr
        ((closedBall_subset_ball smaller).trans subset)⟩
  · intro small
    apply comparisonOfSmallSubmeans finite upper
    intro x hx
    obtain ⟨R,hR,_,bounds⟩ := small x hx
    exact ⟨R,hR,bounds⟩
abbrev SmallRadiusSubmeanCriterion := @proposition_2_4_5

-- Exercise 2.4.11 requests the reverse implication proved above.
abbrev exercise_2_4_11 := @proposition_2_4_5
abbrev SmallRadiusComparisonExercise := @exercise_2_4_11

-- Exercise 2.4.26(a). Use the harmonic replacement on the larger
-- disc. The comparison inequality holds on the whole smaller
-- circle, and the replacement has the same mean on both circles.
theorem exercise_2_4_26_a {U : Set ℂ} {f : ℂ → EReal} (h : p078_l30 U f)
    {a : ℂ} {r R : ℝ} (nonneg : 0 ≤ r) (order : r ≤ R) (disc : closedBall a R ⊆ U)
    {value : EReal} (lower : circleMeanAtLeast f a r value) :
    circleMeanAtLeast f a R value := by
  rcases order.eq_or_lt with same | smaller
  · rwa [← same]
  have radius := nonneg.trans_lt smaller
  apply circleMeanAtLeast_of_majorants radius (h.2.1.mono (sphere_subset_closedBall.trans disc))
  intro b cont edge
  obtain ⟨harmonic,continuous,trace⟩ := (exercise_2_4_6 radius cont).1
  rw [closure_ball _ radius.ne'] at continuous
  rw [frontier_ball _ radius.ne'] at trace
  let v := discPoisson a R b
  have inner : closedBall a r ⊆ ball a R := closedBall_subset_ball smaller
  have bound (z) (hz : z ∈ sphere a r) : f z ≤ ↑(v z) :=
    h.2.2 a R radius disc v continuous harmonic (fun y hy => by
      unfold v
      rw [trace hy]
      exact edge y hy) z (inner (sphere_subset_closedBall hz))
  have innerMean : Real.circleAverage v a r = v a := by
    rcases nonneg.eq_or_lt with zero | positive
    · rw [← zero,Real.circleAverage_zero]
    exact (proposition_2_4_3_i_forward harmonic positive inner).symm
  have outerMean : v a = Real.circleAverage b a R := discPoissonCenter a R b
  have compare := lower v (harmonic.continuousOn.mono (sphere_subset_closedBall.trans inner))
    bound 0 (by simp)
  simpa only [zero_div,sub_zero,innerMean,outerMean] using compare
abbrev CircleMeansIncreaseWithRadius := @exercise_2_4_26_a

end ExtendedMeans

theorem exercise_2_4_13 {a : ℂ} {r ε : ℝ} {u : ℂ → ℝ}
    (hr : 0 < r) (he : 0 < ε) (hu : HarmonicOnNhd u (ball a r))
    (c : ContinuousOn u (closedBall a r)) :
    ∃ V, IsOpen V ∧ closedBall a r ⊆ V ∧ ∃ v : ℂ → ℝ, HarmonicOnNhd v V ∧
      ∀ z ∈ closedBall a r, u z ≤ v z ∧ v z ≤ u z + ε := by
  obtain ⟨δ,hδ,b⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous c) (ε/2) (by linarith)
  obtain ⟨t,ht,h⟩ := exists_between (show max 0 (1 - δ/r) < (1:ℝ) from
    max_lt one_pos (sub_lt_self 1 (div_pos hδ hr)))
  have p : 0 < t := (le_max_left _ _).trans_lt ht
  let L (z : ℂ) := a + (t : ℂ) * (z - a)
  have d : Differentiable ℂ L := by unfold L; fun_prop
  let V := L ⁻¹' ball a r
  have o : IsOpen V := isOpen_ball.preimage d.continuous
  have s : closedBall a r ⊆ V := by
    intro z hz
    change dist (L z) a < r
    unfold L; rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos p,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) p.le).trans_lt
      (mul_lt_of_lt_one_left hr h)
  obtain ⟨F,hF,e⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have k : HarmonicOnNhd (u ∘ L) V := by
    intro z hz
    have eq : (fun y => (F (L y)).re) =ᶠ[𝓝 z] u ∘ L :=
      (eventually_mem_set.mpr (o.mem_nhds hz)).mono fun _ hy => e hy
    exact (harmonicAt_congr_nhds eq).mp ((hF _ hz).comp (d.analyticAt z)).harmonicAt_re
  refine ⟨V,o,s,_,k.add (harmonicOnNhd_const (ε/2)),fun z hz => ?_⟩
  have close : dist (L z) z < δ := by
    have q : (1 - t) * r < δ := (lt_div_iff₀ hr).mp
      (by linarith [(le_max_right _ _).trans_lt ht])
    rw [dist_eq_norm,show L z - z = ((t-1 : ℝ) : ℂ) * (z-a) by
      unfold L; push_cast; ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr h),neg_sub,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (sub_nonneg.mpr h.le)).trans_lt q
  have le := b _ (ball_subset_closedBall (s hz)) _ hz close
  rw [Real.dist_eq,abs_lt] at le
  change u z ≤ u (L z) + ε/2 ∧ u (L z) + ε/2 ≤ u z + ε
  constructor <;> linarith
abbrev HarmonicDiscMajorants := @exercise_2_4_13

theorem p082_l21 {U : Set ℂ} {f : ℂ → EReal}
    (nt : ∀ z ∈ U, f z ≠ ⊤) (usc : UpperSemicontinuousOn f U)
    (test : ∀ a r, 0 < r → closedBall a r ⊆ U →
      ∀ V, IsOpen V → closedBall a r ⊆ V → ∀ g : ℂ → ℝ, HarmonicOnNhd g V →
        (∀ z ∈ sphere a r, f z ≤ g z) → ∀ z ∈ ball a r, f z ≤ g z) :
    p078_l30 U f := by
  refine ⟨nt,usc,fun a r hr s g c h b z hz => ?_⟩
  by_contra! bad
  obtain ⟨y,hy,lt⟩ := EReal.exists_between_coe_real bad
  have p := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy)
  obtain ⟨V,o,t,v,d,e⟩ := exercise_2_4_13 hr p h c
  have m := test a r hr s V o t v d
    (fun x hx => (b x hx).trans (EReal.coe_le_coe (e x (sphere_subset_closedBall hx)).1)) z hz
  exact lt.not_ge (m.trans (EReal.coe_le_coe (by
    linarith [(e z (ball_subset_closedBall hz)).2])))
abbrev ClosedDiscTests := @p082_l21

-- A local maximum restricts to a local maximum on every real line.
-- In particular, both diagonal entries in the trace are nonpositive.
private lemma hessianAtMaximum {f : ℂ → ℝ} {x : ℂ} (smooth : ContDiffAt ℝ 2 f x)
    (maximum : IsLocalMax f x) (v : ℂ) : p058_l58 f x v v ≤ 0 := by
  let line := fun t : ℝ => x + t • v
  have origin : line 0 = x := by simp [line]
  have velocity (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id' t).smul_const v).const_add x
  have along : IsLocalMax (f ∘ line) 0 :=
    IsLocalMax.comp_continuous (by rwa [origin]) (velocity 0).continuousAt
  have approaches : Tendsto line (𝓝 0) (𝓝 x) := origin ▸ (velocity 0).continuousAt
  have first : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (f ∘ line) (fderiv ℝ f (line t) v) t := by
    filter_upwards [approaches.eventually (smooth.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (velocity t)
  have gradient : ContDiffAt ℝ 1 (fderiv ℝ f) (line 0) := by
    rw [origin]
    exact smooth.fderiv_right (by norm_num)
  have derivative := gradient.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 (velocity 0)
  have second : HasDerivAt (fun t => fderiv ℝ f (line t) v) (p058_l58 f x v v) 0 := by
    simpa [Function.comp_def,p058_l58,origin] using derivative.clm_apply (hasDerivAt_const 0 v)
  have value : deriv (deriv (f ∘ line)) 0 = p058_l58 f x v v :=
    (second.congr_of_eventuallyEq (first.mono fun _ ht => ht.deriv)).deriv
  by_contra! positive
  have minimum := isLocalMin_of_deriv_deriv_pos (value.trans_gt positive)
    along.deriv_eq_zero first.self_of_nhds.continuousAt
  have constant : f ∘ line =ᶠ[𝓝 0] fun _ => (f ∘ line) 0 := by
    filter_upwards [along,minimum] with t upper lower
    exact le_antisymm upper lower
  have zero := constant.deriv.deriv_eq
  rw [value] at zero
  exact positive.ne' (by simpa using zero)

lemma planeLaplacianTrace (f : ℂ → ℝ) (p : ℂ) :
    Laplacian.laplacian f p = p058_l58 f p 1 1 + p058_l58 f p I I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply,p058_l58]

private lemma strictTraceBoundaryMaximum {f : ℂ → ℝ} {a : ℂ} {r : ℝ}
    (continuous : ContinuousOn f (closedBall a r))
    (smooth : ∀ z ∈ ball a r, ContDiffAt ℝ 2 f z)
    (positive : ∀ z ∈ ball a r, 0 < Laplacian.laplacian f z)
    (boundary : ∀ z ∈ sphere a r, f z ≤ 0) : ∀ z ∈ ball a r, f z ≤ 0 := by
  intro z hz
  obtain ⟨x,hx,maximum⟩ := (isCompact_closedBall a r).exists_isMaxOn
    ⟨z,ball_subset_closedBall hz⟩ continuous
  rcases (mem_closedBall.mp hx).eq_or_lt with edge | inside
  · exact (maximum (ball_subset_closedBall hz)).trans (boundary x (mem_sphere.mpr edge))
  have interior := mem_ball.mpr inside
  have localMax := maximum.isLocalMax (closedBall_mem_nhds_of_mem interior)
  have diagonal := hessianAtMaximum (smooth x interior) localMax
  have trace := positive x interior
  rw [planeLaplacianTrace] at trace
  exact False.elim (trace.not_ge (add_nonpos (diagonal 1) (diagonal I)))

-- Supplied converse. If the Laplacian were negative on a small disc,
-- the harmonic replacement minus f would have positive Laplacian and
-- zero boundary values. Comparison from both sides forces equality.
theorem exercise_2_4_14 {U : Set ℂ} {f : ℂ → ℝ} (opened : IsOpen U)
    (smooth : ContDiffOn ℝ 2 f U) (subharmonic : p078_l30 U (fun z => ↑(f z))) :
    ∀ p ∈ U, 0 ≤ Laplacian.laplacian f p := by
  intro p hp
  by_contra! negative
  have gradient : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    (smooth.contDiffAt (opened.mem_nhds hp)).fderiv_right (by norm_num)
  have directional (v : ℂ) : ContinuousAt (fun z => p058_l58 f z v v) p :=
    ((gradient.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).clm_apply
      continuousAt_const
  have trace : ContinuousAt (Laplacian.laplacian f) p := by
    rw [show Laplacian.laplacian f = _ from funext (planeLaplacianTrace f)]
    exact (directional 1).add (directional I)
  obtain ⟨r,radius,near⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (opened.mem_nhds hp) (trace.eventually (gt_mem_nhds negative)))
  have subset : closedBall p r ⊆ U := fun _ hz => (near hz).1
  let g := discPoisson p r f
  have solution : p079_l27 (ball p r) f g :=
    (exercise_2_4_6 radius (smooth.continuousOn.mono
      (sphere_subset_closedBall.trans subset))).1
  obtain ⟨harmonic,closed,boundary⟩ := solution
  rw [closure_ball _ radius.ne'] at closed
  rw [frontier_ball _ radius.ne'] at boundary
  have regular (z) (hz : z ∈ ball p r) : ContDiffAt ℝ 2 f z :=
    smooth.contDiffAt (opened.mem_nhds (subset (ball_subset_closedBall hz)))
  have reverse : ∀ z ∈ ball p r, (g-f) z ≤ 0 := by
    apply strictTraceBoundaryMaximum (closed.sub (smooth.continuousOn.mono subset))
      (fun z hz => (harmonic z hz).1.sub (regular z hz))
    · intro z hz
      rw [(harmonic z hz).1.laplacian_sub (regular z hz),
        (harmonic z hz).2.self_of_nhds,Pi.zero_apply,zero_sub]
      exact neg_pos.mpr (near (ball_subset_closedBall hz)).2
    · exact fun _ hz => sub_nonpos.mpr (boundary hz).le
  have forward := subharmonic.2.2 p r radius subset g closed harmonic
    (fun _ hz => EReal.coe_le_coe (boundary hz).ge)
  have equal : f =ᶠ[𝓝 p] g := by
    filter_upwards [ball_mem_nhds p radius] with z hz
    exact le_antisymm (EReal.coe_le_coe_iff.mp (forward z hz)) (sub_nonpos.mp (reverse z hz))
  have harmonicAtPoint := (harmonicAt_congr_nhds equal).mpr (harmonic p (mem_ball_self radius))
  exact negative.ne harmonicAtPoint.2.self_of_nhds
abbrev SubharmonicLaplacianNonnegative := @exercise_2_4_14

-- Lebl's quadratic perturbation. Subtract its maximum on the closed
-- disc, so that adding it never increases the boundary values.
theorem proposition_2_4_6 {U : Set ℂ} {f : ℂ → ℝ} (opened : IsOpen U)
    (smooth : ContDiffOn ℝ 2 f U) :
    p078_l30 U (fun z => ↑(f z)) ↔ ∀ p ∈ U, 0 ≤ Laplacian.laplacian f p := by
  refine ⟨exercise_2_4_14 opened smooth,?_⟩
  intro nonnegative
  refine ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn smooth.continuousOn).upperSemicontinuousOn,?_⟩
  intro a r radius subset g closed harmonic boundary z hz
  obtain ⟨w,_,maximum⟩ := (isCompact_closedBall a r).exists_isMaxOn
    ⟨a,mem_closedBall_self radius.le⟩
    (show ContinuousOn (fun x : ℂ => ‖x‖^2) (closedBall a r) by fun_prop)
  let M := ‖w‖^2
  -- radial x = ‖x‖² - 1, hence this is exactly ‖x‖² - M.
  let Q := (radial : ℂ → ℝ) - (fun _ => M - 1)
  have radialSmooth : ContDiff ℝ 2 (radial : ℂ → ℝ) :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  have quadratic : ContDiff ℝ 2 Q := radialSmooth.sub contDiff_const
  have trace (x : ℂ) : Laplacian.laplacian Q x = 4 := by
    unfold Q
    rw [radialSmooth.contDiffAt.laplacian_sub contDiffAt_const,laplacian_const,
      Pi.zero_apply,sub_zero,planeLaplacianTrace,radial_hess,radial_hess,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_one,norm_I]
    norm_num
  have regular (x) (hx : x ∈ ball a r) : ContDiffAt ℝ 2 f x :=
    smooth.contDiffAt (opened.mem_nhds (subset (ball_subset_closedBall hx)))
  have perturbed (t : ℝ) (positive : 0 < t) : (f - g + t • Q) z ≤ 0 := by
    have scaled : ContDiff ℝ 2 (t • Q) := contDiff_const.smul quadratic
    apply strictTraceBoundaryMaximum
      (((smooth.continuousOn.mono subset).sub closed).add scaled.continuous.continuousOn)
      (fun x hx => ((regular x hx).sub (harmonic x hx).1).add scaled.contDiffAt) _ _ z hz
    · intro x hx
      have hg := harmonic x hx
      have difference : ContDiffAt ℝ 2 (f - g) x := (regular x hx).sub hg.1
      rw [difference.laplacian_add scaled.contDiffAt,
        (regular x hx).laplacian_sub hg.1,hg.2.self_of_nhds,Pi.zero_apply,sub_zero,
        laplacian_smul t quadratic.contDiffAt,trace,smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (nonnegative x (subset (ball_subset_closedBall hx)))
        (by positivity)
    · intro x hx
      have bound : ‖x‖^2 ≤ M := maximum (sphere_subset_closedBall hx)
      have shift : Q x ≤ 0 := by
        change ‖x‖^2 - 1 - (M - 1) ≤ 0
        linarith
      exact add_nonpos (sub_nonpos.mpr (EReal.coe_le_coe_iff.mp (boundary x hx)))
        (mul_nonpos_of_nonneg_of_nonpos positive.le shift)
  have limit : Tendsto (fun n : ℕ => f z - g z + (1 / ((n : ℝ)+1)) * Q z)
      atTop (𝓝 (f z - g z)) := by
    simpa using (tendsto_const_nhds (x := f z - g z)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Q z))
  exact EReal.coe_le_coe (sub_nonpos.mp (le_of_tendsto limit
    (Eventually.of_forall fun n => perturbed (1 / ((n : ℝ)+1)) (by positivity))))
abbrev SubharmonicIffLaplacianNonnegative := @proposition_2_4_6

private lemma supporting_slope {φ : ℝ → ℝ} (m : Monotone φ) (c : ConvexOn ℝ univ φ)
    (x : ℝ) : ∃ k ≥ 0, ∀ y, φ x + k * (y - x) ≤ φ y := by
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  refine ⟨derivWithin φ (Ioi x) x,(m.monotoneOn _).derivWithin_nonneg,fun y => ?_⟩
  rcases lt_trichotomy x y with h|h|h
  · have b := c.rightDeriv_le_slope_of_mem_interior hx (mem_univ _) h
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at b
    linarith
  · simp [h]
  · have b := (c.slope_le_leftDeriv_of_mem_interior (mem_univ _) hx h).trans
      (c.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at b
    linarith

theorem exercise_2_4_15 {U : Set ℂ} {u : ℂ → ℝ} {φ : ℝ → ℝ}
    (m : Monotone φ) (c : ConvexOn ℝ univ φ) (h : p078_l30 U (fun z => u z)) :
    p078_l30 U (fun z => φ (u z)) := by
  refine ⟨fun _ _ => EReal.coe_ne_top _,?_,?_⟩
  · intro z hz b hb
    have cp : ContinuousAt φ (u z) := (c.continuousOn isOpen_univ).continuousAt (univ_mem)
    obtain ⟨x,hx,xb⟩ := ((show ∀ᶠ y in 𝓝[>] (u z), u z < y from self_mem_nhdsWithin).and
      (((continuous_coe_real_ereal.continuousAt.comp cp).eventually
        (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds)).exists
    exact (h.2.1 z hz x (EReal.coe_lt_coe hx)).mono fun w hw =>
      (EReal.coe_le_coe (m (EReal.coe_lt_coe_iff.mp hw).le)).trans_lt xb
  intro a r hr s g cg hg edge z hz
  apply EReal.coe_le_coe
  obtain ⟨k,p,supp⟩ := supporting_slope m c (u z)
  let B := φ (u z) - k * u z
  have b (y) (hy : y ∈ sphere a r) : B + k * u y ≤ g y := by
    unfold B
    linarith [supp (u y),EReal.coe_le_coe_iff.mp (edge y hy)]
  rcases p.eq_or_lt with e|e
  · exact disc_comparison hr continuousOn_const cg (harmonicOnNhd_const _) hg
      (fun y hy => by simpa [B,← e] using b y hy) z hz
  let v (y : ℂ) := k⁻¹ * (g y - B)
  have hv : HarmonicOnNhd v (ball a r) := (hg.sub (harmonicOnNhd_const B)).const_smul
  have bd (y) (hy : y ∈ sphere a r) : (u y : EReal) ≤ v y := by
    exact EReal.coe_le_coe ((le_inv_mul_iff₀ e).mpr (by linarith [b y hy]))
  have q := (le_inv_mul_iff₀ e).mp (EReal.coe_le_coe_iff.mp
    (h.2.2 a r hr s v (continuousOn_const.mul (cg.sub continuousOn_const)) hv bd z hz))
  unfold B at q
  linarith
abbrev ConvexReparametrization := @exercise_2_4_15

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
