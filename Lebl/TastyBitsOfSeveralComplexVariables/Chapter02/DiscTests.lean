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
