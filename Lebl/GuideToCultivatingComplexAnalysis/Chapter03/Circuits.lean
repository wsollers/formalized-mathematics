import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Paths
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set MeasureTheory Metric
open scoped Real
open scoped Topology ComplexConjugate

variable {r : ℝ} {f : ℂ → ℂ}

theorem p056_l47 (p : ℂ) (hr : 0 < r) : SimpleLoop (circleMap p r) 0 (2*π) ∧
    circleMap p r '' Icc 0 (2*π) = sphere p r ∧
    ∀ f : ℂ → ℂ, Line (circleMap p r) 0 (2*π) f = circleIntegral f p r := by
  have pos : 0 < 2*π := by positivity
  refine ⟨⟨⟨.arc pos (deriv (circleMap p r)) (continuous_circleMap _ _).continuousOn
    (by rw [show deriv (circleMap p r) = fun t => circleMap 0 r t * I from funext (deriv_circleMap p r)]; fun_prop)
    (fun t _ => (differentiable_circleMap p r t).hasDerivAt)
    (fun _ t _ => deriv_circleMap_ne_zero hr.ne'), ?_⟩, ?_⟩, ?_, ?_⟩
  · simpa using ((periodic_circleMap p r) 0).symm
  · simpa [uIoc_of_le pos.le] using injOn_circleMap_of_abs_sub_le
      (c := p) (a := 0) (b := 2*π) hr.ne' (by simp [abs_of_pos pos])
  · refine Subset.antisymm (image_subset_iff.mpr fun t _ => circleMap_mem_sphere _ hr.le _) ?_
    simpa [image_circleMap_Ioc, abs_of_pos hr] using
      image_mono (f := circleMap p r) (Ioc_subset_Icc_self (a := 0) (b := 2*π))
  · intro F
    apply intervalIntegral.integral_congr
    exact fun t _ => mul_comm _ _
abbrev PositiveCircle := @p056_l47

theorem exercise_3_1_1 (k : ℤ) (hk : k ≠ 0) :
    (∫ t : ℝ in 0..2*π, Complex.exp (I * k * t)) = 0 := by
  rw [integral_exp_mul_complex (mul_ne_zero I_ne_zero (by exact_mod_cast hk))]
  have e : I * k * ((2 * π : ℝ) : ℂ) = k * (2 * π * I) := by push_cast; ring
  rw [e]
  simp [Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
abbrev ZeroFourierAverage := exercise_3_1_1

theorem example_3_1_4 (hr : 0 < r) (n : ℤ) :
    (∮ z in C(0,r), z ^ n) = if n = -1 then 2*π*I else 0 := by
  split
  · next e => subst n; simpa using circleIntegral.integral_sub_center_inv 0 hr.ne'
  · next e => simpa using circleIntegral.integral_sub_zpow_of_ne e 0 0 r
abbrev CircleMonomial := @example_3_1_4

theorem exercise_3_1_2 (hr : 0 < r) (d : ℕ) (c : ℤ → ℂ) :
    (∮ z in C(0,r), ∑ n ∈ Finset.Icc (-(d : ℤ)) d, c n * z ^ n) =
      if d = 0 then 0 else c (-1) * (2*π*I) := by
  have h : ∀ n : ℤ, CircleIntegrable (fun z => c n * z ^ n) 0 r := by
    intro n
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul (continuousOn_id.zpow₀ n fun z hz => Or.inl <| by
      intro e; change z = 0 at e; subst z; simp [hr.ne] at hz)
  rw [circleIntegral.integral_fun_sum (fun n _ => h n)]
  simp_rw [circleIntegral.integral_const_mul, example_3_1_4 hr, mul_ite, mul_zero]
  by_cases e : d = 0
  · simp [e]
  · simp [e, show -(d : ℤ) ≤ -1 by omega]
abbrev FiniteLaurentIntegral := @exercise_3_1_2

theorem exercise_3_1_3 (hr : 0 < r) (n : ℤ) :
    (∮ z in C(0,r), conj z ^ n) = if n = 1 then r^2 * (2*π*I) else 0 := by
  calc
    _ = ∮ z in C(0,r), ((r : ℂ)^2)^n * z^(-n) := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have h : ‖z‖ = r := by simpa [mem_sphere] using hz
      have nz : z ≠ 0 := norm_pos_iff.mp (h.symm ▸ hr)
      dsimp only
      rw [zpow_neg, ← inv_zpow, ← mul_zpow, ← h, ← Complex.conj_mul',
        mul_inv_cancel_right₀ nz]
    _ = _ := by
      rw [circleIntegral.integral_const_mul, example_3_1_4 hr]
      by_cases e : n = 1 <;> simp [e]
abbrev CircleConjugatePower := @exercise_3_1_3

theorem exercise_3_1_9 (hf : ContinuousOn f (sphere 0 1)) :
    circleIntegral f 0 1 = (∮ z in C(0,1), f (1/z) / z^2) ∧
    (∮ z in C(0,1), f (1/z) / z^2) = ∮ z in C(0,1), f (conj z) * conj z ^ 2 := by
  constructor
  · let F := fun t => deriv (circleMap 0 1) t * f (circleMap 0 1 t)
    change (∫ t in 0..2*π, F t) = _
    rw [show (∫ t in 0..2*π, F t) = ∫ t in 0..2*π, F (2*π-t) by
      rw [intervalIntegral.integral_comp_sub_left]; simp]
    apply intervalIntegral.integral_congr
    intro t _
    have e : circleMap 0 1 (2*π-t) = 1 / circleMap 0 1 t := by
      simp [circleMap_zero, sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I]
    dsimp only [F]
    rw [deriv_circleMap, deriv_circleMap, e, smul_eq_mul]
    have ne : circleMap 0 1 t ≠ 0 := circleMap_ne_center one_ne_zero
    field_simp
  · apply circleIntegral.integral_congr zero_le_one
    intro z hz
    have h : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    have e : z⁻¹ = conj z := inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj',h]; simp)
    simp [div_eq_mul_inv, ← inv_pow, e]
abbrev ReciprocalCircleSubstitution := @exercise_3_1_9

private def coil (s : ℝ) (t : ℝ) := circleMap 0 s⁻¹ (s^2*t)

private theorem coilD (s t : ℝ) :
    HasDerivAt (coil s) (((s ^ 2 : ℝ) : ℂ) * coil s t * I) t := by
  unfold coil
  simpa only [Function.comp_def, real_smul, mul_assoc, mul_one] using!
    (hasDerivAt_circleMap 0 s⁻¹ (s^2*t)).scomp t ((hasDerivAt_id' t).const_mul (s^2))

theorem exercise_3_1_10_a :
    ∃ γ : ℕ → ℝ → ℂ, TendstoUniformlyOn γ (fun _ => 0) atTop (Icc 0 1) ∧
      ∀ n, RegularPath (γ n) 0 1 ∧ (n : ℝ) ≤ Length (γ n) 0 1 := by
  refine ⟨fun n => coil (n+1), ?_, fun n => ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)] with n hn t _
    simpa [coil, dist_comm, norm_circleMap_zero, one_div, abs_of_pos (by positivity : 0 < ((n : ℝ)+1)⁻¹)]
      using hn
  · let s : ℝ := n+1
    have pos : 0 < s := by unfold s; positivity
    have eq : ∀ t, ‖deriv (coil s) t‖ = s := by
      intro t; rw [(coilD s t).deriv]
      simp [norm_mul, coil, abs_of_pos pos, norm_circleMap_zero, abs_of_pos (inv_pos.mpr pos)]
      field_simp
    refine ⟨.arc zero_lt_one (deriv (coil s)) ?_ ?_ (fun t _ => (coilD s t).differentiableAt.hasDerivAt)
      (fun _ t _ => norm_pos_iff.mp (by rw [eq]; exact pos)), ?_⟩
    · exact (continuous_iff_continuousAt.mpr fun t => (coilD s t).continuousAt).continuousOn
    · rw [show deriv (coil s) = fun t => ((s^2:ℝ):ℂ)*coil s t*I from funext (fun t => (coilD s t).deriv)]
      unfold coil; fun_prop
    · change (n : ℝ) ≤ Length (coil s) 0 1
      simp only [Length, p057_l93, eq, intervalIntegral.integral_const]
      simp [s]
abbrev ShrinkingFastCircuits := exercise_3_1_10_a

theorem p058_l55 :
    ∃ γ : ℕ → ℝ → ℂ, TendstoUniformlyOn γ (fun _ => 0) atTop (Icc 0 1) ∧
      ∀ n, RegularPath (γ n) 0 1 ∧ Line (γ n) 0 1 (starRingEnd ℂ) = I := by
  refine ⟨fun n => coil (n+1), ?_, fun n => ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he))]
      with n hn t _
    simpa [coil,dist_comm,norm_circleMap_zero,one_div,
      abs_of_pos (by positivity : 0 < ((n:ℝ)+1)⁻¹)] using hn
  let s : ℝ := n+1
  have p : 0 < s := by unfold s; positivity
  have r (t) : ‖coil s t‖ = s⁻¹ := by
    simp [coil,norm_circleMap_zero,abs_of_pos (inv_pos.mpr p)]
  have z (t) : coil s t ≠ 0 := norm_pos_iff.mp ((r t).symm ▸ inv_pos.mpr p)
  refine ⟨.arc zero_lt_one _ (by unfold coil; fun_prop)
    (by unfold coil; fun_prop) (fun t _ => coilD s t)
    (fun _ t _ => mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 p.ne')) (z t)) I_ne_zero),?_⟩
  have e (t) : conj (coil s t) * deriv (coil s) t = I := by
    rw [(coilD s t).deriv,show ∀ a b c : ℂ, a * (b * c * I) = b * (c*a) * I by
      intros; ring,mul_conj',r]
    push_cast; field_simp [ofReal_ne_zero.mpr p.ne']
  change Line (coil s) 0 1 (starRingEnd ℂ) = I
  unfold Line definition_3_1_3
  simp_rw [e]; simp
abbrev ShrinkingLoopsNonzeroIntegral := p058_l55

theorem exercise_3_1_10_b {γ : ℕ → ℝ → ℂ} {α : ℝ → ℂ}
    (p : ∀ n, RegularPath (γ n) 0 1) (q : RegularPath α 0 1)
    (u : TendstoUniformlyOn γ α atTop (Icc 0 1))
    (v : TendstoUniformlyOn (fun n => derivWithin (γ n) (Icc 0 1))
      (derivWithin α (Icc 0 1)) atTop (Icc 0 1)) :
    Tendsto (fun n => Length (γ n) 0 1) atTop (𝓝 (Length α 0 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp v (ε/2) (half_pos he)] with n hn
  have i : ∀ {g}, RegularPath g 0 1 → IntervalIntegrable (fun t => ‖deriv g t‖) volume 0 1 :=
    fun {g} h => Pieces.integrable h (fun _ v => ‖v‖) (fun _ _ _ _ w => w.norm)
  rw [dist_eq_norm]
  unfold Length p057_l93
  rw [← intervalIntegral.integral_sub (i (p n)) (i q)]
  have e : (∫ t in (0:ℝ)..1, ‖deriv (γ n) t‖ - ‖deriv α t‖) =
      ∫ t in (0:ℝ)..1, ‖derivWithin (γ n) (Icc 0 1) t‖ - ‖derivWithin α (Icc 0 1) t‖ := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  rw [e]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_)
    (by simp; linarith)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  simpa [Real.norm_eq_abs] using (abs_norm_sub_norm_le _ _).trans
    (show ‖derivWithin (γ n) (Icc 0 1) t - derivWithin α (Icc 0 1) t‖ ≤ ε/2 by
      rw [← dist_eq_norm, dist_comm]; exact (hn t (Ioc_subset_Icc_self ht)).le)
abbrev VelocityControlsLengths := @exercise_3_1_10_b

theorem exercise_3_1_12 (n : ℤ) (hn : n ≠ 0) (hf : ContinuousOn f (sphere 0 1)) :
    let γ := fun t => circleMap 0 1 (n*t)
    RegularPath γ 0 (2*π) ∧ Line γ 0 (2*π) f = n * circleIntegral f 0 1 := by
  intro γ
  let G := circleMap 0 1
  let F := fun t => deriv G t * f (G t)
  have per : Function.Periodic F (2*π) := by
    intro t; unfold F G; rw [deriv_circleMap,deriv_circleMap, periodic_circleMap 0 1 t]
  have dG : deriv G = fun t => G t * I := funext (deriv_circleMap 0 1)
  have cf : Continuous F := by
    have cg : Continuous (f ∘ G) := hf.comp_continuous (continuous_circleMap _ _)
      (fun t => circleMap_mem_sphere _ zero_le_one t)
    exact (show Continuous (deriv G) by rw [dG]; unfold G; fun_prop).mul cg
  have D : ∀ t, HasDerivAt γ ((n : ℂ) * deriv G (n*t)) t := by
    intro t
    simpa [γ, G, Function.comp_def, real_smul] using! (differentiable_circleMap 0 1 (n*t)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_mul (n : ℝ))
  refine ⟨.arc (by positivity) (fun t => (n:ℂ)*deriv G (n*t)) (by unfold γ; fun_prop)
    (by rw [dG]; unfold G; fun_prop) (fun t _ => D t)
    (fun _ t _ => mul_ne_zero (by exact_mod_cast hn) (deriv_circleMap_ne_zero one_ne_zero)), ?_⟩
  calc
    _ = (n : ℝ) • (∫ t in 0..2*π, F (n*t)) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [(D t).deriv]
      simp [F, real_smul, γ, G, mul_left_comm, mul_comm, mul_assoc]
    _ = _ := by
      have e : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      rw [intervalIntegral.integral_comp_mul_left F e, smul_inv_smul₀ e, mul_zero]
      simpa [zsmul_eq_mul, F, G, circleIntegral, smul_eq_mul] using
        per.intervalIntegral_add_zsmul_eq n 0 (fun s t => cf.intervalIntegrable s t)
abbrev SignedMultipleTraversal := @exercise_3_1_12

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
