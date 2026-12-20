import Lebl.BasicAnalysis2.Chapter11.Uniform
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Metric FormalMultilinearSeries
open scoped Topology ENNReal NNReal

def p153_l08 (c : ℕ → ℂ) (a : ℂ) (n : ℕ) (z : ℂ) := c n * (z-a)^n
abbrev PowerTerm := p153_l08 -- 153:8-13 Coefficient n multiplies the n-th power of the displacement.
def p153_l13 (c : ℕ → ℂ) (a : ℂ) :=
  ∃ z ≠ a, ∃ w, OrderedSum (fun n => PowerTerm c a n z) w
abbrev ConvergentPowerSeries := p153_l13 -- 153:13-13 Nontrivial convergence needs a point other than the center.
abbrev p153_l14 (f : ℂ → ℂ) (U : Set ℂ) := AnalyticOnNhd ℂ f U
abbrev ComplexAnalytic := @p153_l14 -- 153:14-21 Local convergent expansions in complex disks.
abbrev p153_l22 (f : ℝ → ℂ) (U : Set ℝ) := AnalyticOnNhd ℝ f U
abbrev RealAnalytic := @p153_l22 -- 153:21-26 Complex-valued local expansions in a real variable.

theorem p153_l46 (c : ℕ → ℂ) (a z : ℂ) :
    Summable (fun n => ‖PowerTerm c a n z‖) ↔ Summable (fun n => ‖c n‖*‖z-a‖^n) := by
  simp only [PowerTerm,p153_l08,norm_mul,norm_pow]
abbrev RadialMajorantSeries := p153_l46 -- 153:44-48 Absolute convergence is the real convergence problem with coefficient norms and radial displacement.

theorem termZero {u : ℕ → ℂ} {w : ℂ} (h : OrderedSum u w) : Tendsto u atTop (𝓝 0) := by
  unfold OrderedSum p141_l47 at h
  simpa [Function.comp_def,Finset.sum_range_succ] using (h.comp (tendsto_add_atTop_nat 1)).sub h

theorem p153_l27 (z : ℂ) : (∃ w, OrderedSum (fun n => z^n) w) ↔ ‖z‖ < 1 := by
  exact ⟨fun ⟨_,h⟩ => tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp (termZero h),
    fun h => ⟨_,(hasSum_geometric_of_norm_lt_one h).tendsto_sum_nat⟩⟩
abbrev GeometricRegion := p153_l27 -- 153:27-41 The geometric series converges exactly inside the unit disk, unlike the rational function.
theorem p153_l30 {z : ℂ} (h : ‖z‖ < 1) : HasSum (fun n : ℕ => z^n) (1/(1-z)) := by
  rw [one_div]; exact hasSum_geometric_of_norm_lt_one h
abbrev GeometricValue := @p153_l30 -- 153:29-38 The value is the reciprocal of one minus the argument.
theorem p154_l03 (z : ℂ) : ((1-z)⁻¹).re = (1-z.re)/((1-z.re)^2+z.im^2) ∧
    ((1-z)⁻¹).im = z.im/((1-z.re)^2+z.im^2) := by
  simp [Complex.inv_re,Complex.inv_im,Complex.normSq_apply,sq]
abbrev ReciprocalSurfaces := p154_l03 -- 154:3-10 Coordinate surfaces of the reciprocal, in particular on the plotted square.

def p154_l17 (c : ℕ → ℂ) := (ofScalars ℂ c).radius
abbrev Radius := p154_l17 -- 154:17-26 Extended convergence radius, possibly zero or infinite.
variable {c : ℕ → ℂ} {a z : ℂ} {r : ℝ}

theorem p154_l27 (c : ℕ → ℂ) :
    (Radius c)⁻¹ = limsup (fun n => ((‖c n‖₊ ^ (1/(n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop := by
  rw [Radius,p154_l17,radius_inv_eq_limsup]
  congr 1; funext n
  rw [show ‖ofScalars ℂ c n‖₊ = ‖c n‖₊ by ext; simp [ofScalars_norm]]
abbrev CauchyHadamard := p154_l27 -- 154:27-155:8 The reciprocal radius is the extended root limsup.

theorem radial {s : ℝ≥0} (h : (s : ℝ≥0∞) < Radius c) :
    Summable fun n => ‖c n‖ * (s : ℝ)^n := by
  simpa only [ofScalars_norm] using (ofScalars ℂ c).summable_norm_mul_pow h
theorem p155_l36 {w : ℂ} (h : OrderedSum (fun n => c n*z^n) w) : ‖z‖ₑ ≤ Radius c := by
  apply (ofScalars ℂ c).le_radius_of_tendsto (r := ‖z‖₊) (l := 0)
  simpa [ofScalars_norm,norm_mul,norm_pow] using (termZero h).norm
abbrev RadiusLowerBound := @p155_l36 -- 155:35-45 Even conditional convergence bounds the radius below.
theorem insideDisk (h : ‖z‖ₑ < Radius c) : Summable (fun n => c n*z^n) := by
  apply Summable.of_norm
  simpa [norm_mul,norm_pow] using radial (s := ‖z‖₊) h

theorem proposition_11_3_1 (c : ℕ → ℂ) (a : ℂ) :
    (∀ z, ‖z-a‖ₑ < Radius c → AbsoluteSum (fun n => PowerTerm c a n z)) ∧
    (∀ z, Radius c < ‖z-a‖ₑ → ¬ Tendsto (fun n => PowerTerm c a n z) atTop (𝓝 0)) ∧
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Radius c →
      TendstoUniformlyOn («prefix» (PowerTerm c a)) (fun z => ∑' n, PowerTerm c a n z)
        atTop (closedBall a r) := by
  refine ⟨fun z h => (p142_l30 _).mpr (insideDisk h).norm,fun z h t => h.not_ge ?_,?_⟩
  · apply (ofScalars ℂ c).le_radius_of_tendsto (r := ‖z-a‖₊) (l := 0)
    simpa [ofScalars_norm,PowerTerm,p153_l08,norm_mul,norm_pow] using t.norm
  intro r p h
  apply tendstoUniformlyOn_tsum_nat (radial (s := ⟨r,p.le⟩) (by rw [← ENNReal.ofReal_coe_nnreal]; exact h))
  intro n z hz
  rw [PowerTerm,p153_l08,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [mem_closedBall,dist_eq_norm] using hz : ‖z-a‖ ≤ r) _) (norm_nonneg _)
abbrev PowerDiskTrichotomy := proposition_11_3_1 -- 154:11-155:34 Inside: absolute convergence, outside: failure of the term test; uniform on smaller closed disks. Includes zero and infinite radii.

theorem p155_l42 {w v : ℂ} (h : OrderedSum (fun n => c n*z^n) v) (e : ‖w‖ < ‖z‖) :
    AbsoluteSum (fun n => c n*w^n) :=
  (p142_l30 _).mpr (insideDisk (lt_of_lt_of_le
    (ENNReal.coe_lt_coe.mpr (show ‖w‖₊ < ‖z‖₊ from e)) (p155_l36 h))).norm
abbrev ConvergencePropagatesInward := @p155_l42 -- 155:42-45 Absolute convergence strictly inward; contrapositively divergence propagates outward.

theorem radiusLower (h : ∀ z : ℂ, ‖z‖ < r → ∃ w, OrderedSum (fun n => c n*z^n) w) :
    ENNReal.ofReal r ≤ Radius c := by
  apply le_of_forall_lt_imp_le_of_dense
  intro s hs
  have t := ne_top_of_lt hs
  obtain ⟨w,k⟩ := h s.toReal (by simpa using (ENNReal.lt_ofReal_iff_toReal_lt t).mp hs)
  simpa [← ofReal_norm,ENNReal.ofReal_toReal t] using p155_l36 k

theorem p154_l19 (c : ℕ → ℂ) (a : ℂ) : ConvergentPowerSeries c a ↔ 0 < Radius c := by
  constructor
  · rintro ⟨z,hz,w,h⟩
    exact (enorm_pos.mpr (sub_ne_zero.mpr hz)).trans_le (p155_l36 h)
  intro h
  obtain ⟨s,l,m⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have p : 0 < (s : ℝ) := by exact_mod_cast l
  have k : ‖a+(s : ℝ)-a‖ₑ < Radius c := by simpa [← ofReal_norm] using m
  exact ⟨a+s,by simp [p.ne'],_,(insideDisk k).hasSum.tendsto_sum_nat⟩
abbrev PositiveRadiusCriterion := p154_l19 -- 154:17-19 Noncentral convergence is equivalent to a strictly positive radius.

set_option maxHeartbeats 1200000 in
theorem example_11_3_2 : Radius (fun _ => 1) = 1 ∧
    Radius (fun n => 1/(n.factorial : ℂ)) = ⊤ ∧ Radius (fun n => (n : ℂ)^n) = 0 := by
  refine ⟨le_antisymm ?_ ?_,?_,?_⟩
  · by_contra! h
    have t := insideDisk (c := fun _ => 1) (z := 1) (by simpa using h)
    simpa using t.tendsto_atTop_zero
  · simpa using radiusLower (c := fun _ => 1) (r := 1) (fun z hz => by simpa using (p153_l27 z).mpr hz)
  · apply (ofScalars ℂ (fun n => 1/(n.factorial : ℂ))).radius_eq_top_iff_summable_norm.mpr
    intro s
    simpa [ofScalars_norm,norm_div,div_eq_mul_inv,mul_comm] using Real.summable_pow_div_factorial s
  · by_contra k
    obtain ⟨z,hz,w,t⟩ := (p154_l19 (fun n => (n : ℂ)^n) 0).mpr (pos_of_ne_zero k)
    obtain ⟨n,a,b⟩ := (((termZero t).norm.eventually (gt_mem_nhds
      (show ‖(0 : ℂ)‖ < 1 by simp))).and (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (1/‖z‖)))).exists
    simp [PowerTerm,p153_l08,norm_mul,norm_pow,← mul_pow] at a
    exact a.not_ge (one_le_pow₀ ((div_lt_iff₀ (norm_pos_iff.mpr hz)).mp b).le)
abbrev ThreeRadii := example_11_3_2 -- 155:46-62 Geometric, factorial and n-to-the-n coefficients realize the three regimes.

theorem example_11_3_3 (e : a ≠ 1) :
    let b := fun n : ℕ => 1/(1-a)^(n+1)
    Radius b = ‖1-a‖ₑ ∧ AnalyticAt ℂ (fun z => 1/(1-z)) a ∧
    ∀ z : ℂ, ‖z-a‖ < ‖1-a‖ → HasSum (fun n => b n*(z-a)^n) (1/(1-z)) := by
  intro b
  have v := sub_ne_zero.mpr (Ne.symm e)
  have H (y : ℂ) (hy : ‖y‖ < ‖1-a‖) : HasSum (fun n => b n*y^n) (1/(1-a-y)) := by
    have l : ‖y/(1-a)‖ < 1 := by rw [norm_div,div_lt_one (norm_pos_iff.mpr v)]; exact hy
    have j : 1-a-y ≠ 0 := sub_ne_zero.mpr (fun t => by simp [t] at hy)
    convert! (p153_l30 l).mul_left (1/(1-a)) using 1
    · funext n; unfold b; rw [div_pow,pow_succ]; field_simp
    · field_simp <;> ring
  refine ⟨le_antisymm ?_ ?_,by fun_prop (disch := assumption),fun z hz => by
    simpa [sub_sub_sub_cancel_right] using H (z-a) hz⟩
  · by_contra! t
    have u := (insideDisk t).tendsto_atTop_zero
    have w (n : ℕ) : b n*(1-a)^n = (1-a)⁻¹ := by unfold b; rw [pow_succ]; field_simp
    simp_rw [w] at u
    exact (inv_ne_zero v) (tendsto_nhds_unique tendsto_const_nhds u)
  · rw [← ofReal_norm]; exact radiusLower fun y hy => ⟨_,(H y hy).tendsto_sum_nat⟩
abbrev ReciprocalAtEveryCenter := @example_11_3_3 -- 155:63-101 Expansion at a nonsingular center has radius exactly its distance to the pole.

theorem onDisk {f : ℂ → ℂ} (p : 0 < r)
    (h : ∀ z ∈ ball a r, OrderedSum (fun n => c n*(z-a)^n) (f z)) :
    HasFPowerSeriesOnBall f (ofScalars ℂ c) a (ENNReal.ofReal r) := by
  have l : ENNReal.ofReal r ≤ Radius c := radiusLower fun z hz =>
    ⟨f (a+z),by simpa using h (a+z) (by simpa [mem_ball,dist_eq_norm] using hz)⟩
  refine ⟨l,ENNReal.ofReal_pos.mpr p,fun {y} hy => ?_⟩
  have k : ‖y‖ < r := by simpa [mem_eball,edist_dist,ENNReal.ofReal_lt_ofReal_iff p] using hy
  have s := insideDisk (c := c) (z := y) (lt_of_lt_of_le
    (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_ofReal_iff p |>.mpr k) l)
  have t := h (a+y) (by simpa [mem_ball,dist_eq_norm] using k)
  simp only [add_sub_cancel_left] at t
  rw [← tendsto_nhds_unique s.hasSum.tendsto_sum_nat t]
  simpa [ofScalars_apply_eq,mul_comm] using s.hasSum

theorem proposition_11_3_4 {f : ℂ → ℂ} (p : 0 < r)
    (h : ∀ z ∈ ball a r, OrderedSum (fun n => c n*(z-a)^n) (f z)) :
    AnalyticOnNhd ℂ f (ball a r) ∧ ContinuousOn f (ball a r) := by
  have q : AnalyticOnNhd ℂ f (ball a r) := by
    simpa [Metric.eball_ofReal] using (onDisk p h).analyticOnNhd
  exact ⟨q,q.continuousOn⟩
abbrev PowerSeriesContinuous := @proposition_11_3_4 -- 156:5-16 On the open disk of convergence the sum is analytic and continuous.

end Lebl.BasicAnalysis2.Chapter11
