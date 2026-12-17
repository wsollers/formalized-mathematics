import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Principles
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
open Complex Filter Metric Set
open scoped Real ENNReal Topology
variable {U : Set ℂ} {f : ℂ → ℂ} {a z w : ℂ} {r s : ℝ}

abbrev p010_l32 (a : ℂ) (r : ℝ) := ball a r
abbrev Disc := p010_l32

theorem p010_l39 (hr : 0 < r) (hs : closure (Disc a r) ⊆ U) :
    Disc a r = {z | ‖z - a‖ < r} ∧ closedBall a r ⊆ U ∧
    frontier (Disc a r) = sphere a r ∧ sphere a r ⊆ U := by
  rw [Disc, p010_l32, closure_ball a hr.ne'] at hs
  exact ⟨Set.ext fun _ => mem_ball_iff_norm, hs, frontier_ball _ hr.ne',
    sphere_subset_closedBall.trans hs⟩
abbrev ClosedDiscAndBoundary := @p010_l39

theorem p010_l41 (hz : z ∈ ball a r) (hw : w ∈ sphere a r) :
    ‖(z - a) / (w - a)‖ = ‖z - a‖ / r ∧ ‖(z - a) / (w - a)‖ < 1 := by
  rw [norm_div, mem_sphere_iff_norm.mp hw]
  exact ⟨rfl, (div_lt_one (pos_of_mem_ball hz)).mpr (mem_ball_iff_norm.mp hz)⟩
abbrev KernelRatio := @p010_l41

theorem p010_l56 (hs : s < r) (hz : z ∈ closedBall a s) (hw : w ∈ sphere a r) :
    ‖(z - a) / (w - a)‖ ≤ s / r ∧ s / r < 1 := by
  have h := mem_closedBall_iff_norm.mp hz
  have hr := lt_of_le_of_lt ((norm_nonneg _).trans h) hs
  rw [norm_div, mem_sphere_iff_norm.mp hw]
  exact ⟨div_le_div_of_nonneg_right h hr.le, (div_lt_one hr).mpr hs⟩
abbrev UniformKernelRatio := @p010_l56

theorem p010_l66 (hz : z ∈ ball a r) (hw : w ∈ sphere a r) :
    HasSum (fun k : ℕ => ((z - a) / (w - a)) ^ k) ((w - a) / (w - z)) := by
  have hn : w - a ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere hw (pos_of_mem_ball hz).ne')
  have e : 1 - (z - a) / (w - a) = (w - z) / (w - a) := by
    field_simp <;> ring
  have h := hasSum_geometric_of_norm_lt_one (p010_l41 hz hw).2
  rwa [e, inv_div] at h
abbrev GeometricKernelSum := @p010_l66

def ratio (a : ℂ) (p : ℂ × ℂ) := (p.1 - a) / (p.2 - a)

theorem p010_l80 (a : ℂ) (hs : 0 ≤ s) (hsr : s < r) :
    TendstoUniformlyOn (fun N p => ∑ k ∈ Finset.range N, ‖ratio a p‖ ^ k)
      (fun p => ∑' k : ℕ, ‖ratio a p‖ ^ k) atTop (closedBall a s ×ˢ sphere a r) ∧
    TendstoUniformlyOn (fun N p => ∑ k ∈ Finset.range N, ratio a p ^ k)
      (fun p => (p.2 - a) / (p.2 - p.1)) atTop (closedBall a s ×ˢ sphere a r) := by
  have hr := hs.trans_lt hsr
  have h := summable_geometric_of_lt_one (div_nonneg hs hr.le) ((div_lt_one hr).mpr hsr)
  have bound (k : ℕ) (p : ℂ × ℂ) (hp : p ∈ closedBall a s ×ˢ sphere a r) :
      ‖ratio a p‖ ^ k ≤ (s / r) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (p010_l56 hsr hp.1 hp.2).1 k
  constructor
  · exact tendstoUniformlyOn_tsum_nat (f := fun k p => ‖ratio a p‖ ^ k) h
      (fun k p hp => by rw [norm_pow, norm_norm]; exact bound k p hp)
  · have hu := tendstoUniformlyOn_tsum_nat (s := closedBall a s ×ˢ sphere a r)
      (f := fun k p => ratio a p ^ k) h (fun k p hp => by rw [norm_pow]; exact bound k p hp)
    exact hu.congr_right fun p hp =>
      (p010_l66 (closedBall_subset_ball hsr hp.1) hp.2).tsum_eq
abbrev UniformAbsoluteKernelExpansion := @p010_l80

theorem p011_l03 (a : ℂ) (hr : 0 < r) :
    circleMap a r '' Ioc 0 (2 * π) = frontier (Disc a r) ∧
    InjOn (circleMap a r) (Ioc 0 (2 * π)) ∧
    ∀ t, deriv (circleMap a r) t = (circleMap a r t - a) * I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [image_circleMap_Ioc, abs_of_pos hr, Disc, p010_l32, frontier_ball a hr.ne']
  · rw [← Set.uIoc_of_le Real.two_pi_pos.le]
    exact injOn_circleMap_of_abs_sub_le hr.ne' (by simp [abs_of_pos Real.two_pi_pos])
  · intro t
    rw [deriv_circleMap, circleMap_sub_center]
abbrev PositiveDiscContour := @p011_l03

theorem p011_l87 (hz : z ∈ ball a r) (hw : w ∈ sphere a r) :
    1 / (w - z) = 1 / (w - a) * ((w - a) / (w - z)) := by
  rw [← mul_div_assoc, one_div (w - a), inv_mul_cancel₀
    (sub_ne_zero.mpr (ne_of_mem_sphere hw (pos_of_mem_ball hz).ne'))]
abbrev FactorCauchyKernel := @p011_l87

theorem p011_l20 (f : ℂ → ℂ) (hz : z ∈ ball a r) (hw : w ∈ sphere a r) :
    f w / (w - z) = f w / (w - a) * ∑' k : ℕ, ((z - a) / (w - a)) ^ k := by
  rw [(p010_l66 hz hw).tsum_eq, div_eq_mul_one_div (f w) (w - z), p011_l87 hz hw]
  ring
abbrev ExpandCauchyIntegrand := @p011_l20

def p011_l100 (f : ℂ → ℂ) (a : ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ w in C(a, r), f w / (w - a) ^ (k + 1)
abbrev CauchyCoefficient := p011_l100

private theorem diagonalTerm (f : ℂ → ℂ) (a v : ℂ) (r : ℝ) (k : ℕ) :
    CauchyCoefficient f a r k * v ^ k = cauchyPowerSeries f a r k (fun _ => v) := by
  rw [CauchyCoefficient, p011_l100, cauchyPowerSeries_apply]
  simp only [smul_eq_mul]
  rw [mul_assoc, mul_comm _ (v ^ k), ← circleIntegral.integral_const_mul]
  congr 1
  apply congrArg (fun g : ℂ → ℂ => circleIntegral g a r)
  funext w
  simp only [div_eq_mul_inv, mul_pow, pow_succ, mul_inv_rev, inv_pow]
  ring

theorem p011_l35 (h : CircleIntegrable f a r) (hz : z ∈ ball a r) :
    HasSum (fun k => CauchyCoefficient f a r k * (z - a) ^ k)
      ((2 * π * I : ℂ)⁻¹ * ∮ w in C(a, r), f w / (w - z)) := by
  have e := hasSum_cauchyPowerSeries_integral h (mem_ball_iff_norm.mp hz)
  rw [add_sub_cancel] at e
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    (e.congr_fun (g := fun k => CauchyCoefficient f a r k * (z - a) ^ k)
      (diagonalTerm f a (z - a) r))
abbrev IntegrateKernelSeries := @p011_l35

theorem p011_l47 (h : DiffContOnCl ℂ f (ball a r)) (hz : z ∈ ball a r) :
    HasSum (fun k => CauchyCoefficient f a r k * (z - a) ^ k) (f z) := by
  rw [p011_l04 h hz]
  exact p011_l35 ((h.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable
    (pos_of_mem_ball hz).le) hz
abbrev CauchySeriesOnDisc := @p011_l47

theorem p010_l21 (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) (ha : a ∈ U) :
    ∃ r > 0, closedBall a r ⊆ U ∧ ∃ c : ℕ → ℂ, ∀ z ∈ ball a r,
      OrderedPowerSum c (z - a) (f z) := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds ha)
  have h := DiffContOnCl.mk_ball (hf.mono (ball_subset_closedBall.trans hs))
    (hf.continuousOn.mono hs)
  exact ⟨r, hr, hs, CauchyCoefficient f a r, fun z hz =>
    (p011_l47 h hz).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩
abbrev LocalHolomorphicPowerSum := @p010_l21

def p011_l98 (U : Set ℂ) (a : ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ {r : ℝ | 0 < r ∧ ball a r ⊆ U}, ENNReal.ofReal r
abbrev InscribedRadius := p011_l98

theorem p011_l97 (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) (ha : a ∈ U) :
    0 < InscribedRadius U a ∧ ∀ z ∈ eball a (InscribedRadius U a),
      HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * iteratedDeriv k f a * (z - a) ^ k) (f z) := by
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hu a ha
  unfold InscribedRadius p011_l98
  constructor
  · exact lt_biSup_iff.mpr ⟨s, ⟨hs, hsU⟩, ENNReal.ofReal_pos.mpr hs⟩
  · intro z hz
    obtain ⟨r, hr, hzr⟩ := lt_biSup_iff.mp (Metric.mem_eball.mp hz)
    have hzr' : z ∈ eball a (ENNReal.ofReal r) := hzr
    rw [Metric.eball_ofReal] at hzr'
    apply (Complex.hasSum_taylorSeries_on_ball (hf.mono hr.2) hzr').congr_fun
    intro k
    simp only [smul_eq_mul]
    ring
abbrev TaylorOnLargestInscribedDisc := @p011_l97

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
