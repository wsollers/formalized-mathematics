import Zorich.MathematicalAnalysis1.AppendixE.Mass
import Zorich.MathematicalAnalysis1.Chapter06.Averages
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

namespace Zorich.MathematicalAnalysis1.AppendixE
noncomputable section
open Chapter06 Set MeasureTheory Filter Topology Function
open scoped ContDiff
variable {a b x r : ℝ} {f : ℝ → ℝ}

def equation_e_6 (a b : ℝ) (f φ : ℝ → ℝ) := ∫ t in a..b, f t * φ t
abbrev IntervalTestAction := equation_e_6

abbrev p602_l36 (a b : ℝ) :=
  TestFunction (⟨Ioo a b,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤
abbrev SmoothInteriorTests := p602_l36

theorem equation_e_7 (hf : Proper f a b) (φ : p602_l36 a b) :
    Proper (fun t => f t * φ t) a b ∧
    Integrable ((Icc a b).indicator f) volume ∧
    (Icc a b).indicator (⇑φ) = φ ∧
    equation_e_6 a b f φ = ∫ t, (Icc a b).indicator f t * φ t := by
  have sub : support (⇑φ) ⊆ Ioo a b := (subset_tsupport _).trans φ.tsupport_subset
  refine ⟨proposition_6_1_4_e hf (corollary_6_1_1 hf.1 φ.continuous.continuousOn),
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hf.1.le).mp (bridge hf).1),
    indicator_eq_self.mpr (sub.trans Ioo_subset_Icc_self), ?_⟩
  unfold equation_e_6
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    ((support_mul_subset_right f (⇑φ)).trans (sub.trans Ioo_subset_Ioc_self))]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : φ t = 0
  · simp [h]
  rw [indicator_of_mem (Ioo_subset_Icc_self (sub h))]
abbrev ExtendBothFactorsByZero := @equation_e_7

def p603_l04 (r : ℝ) := (Icc (-r) r).indicator (fun _ => (1 : ℝ)/(2*r))
abbrev RectangularPulse := p603_l04

def p603_l08 (r : ℝ) (k : ℝ → ℝ) :=
  ContDiff ℝ ∞ k ∧ (∀ t, 0 ≤ k t) ∧ (∀ t, r ≤ |t| → k t = 0) ∧ (∫ t, k t) = 1
abbrev UnitSmoothKernel := p603_l08

theorem problem_e_5_2_b_obstruction (hr : 0 < r) :
    ∀ k : ℝ → ℝ, p603_l08 r k →
      (∫ t, |k t - (Icc r r).indicator (fun _ => 1/(2*r)) t|) = 1 := by
  intro k h
  refine Eq.trans ?_ h.2.2.2
  apply integral_congr_ae
  filter_upwards [volume.ae_ne r] with t ht
  simp [Icc_self, ht, abs_of_nonneg (h.2.1 t)]
abbrev SingletonPulseCannotApproximate := @problem_e_5_2_b_obstruction

lemma bumpKernel (u : ContDiffBump (0 : ℝ)) : p603_l08 u.rOut (u.normed volume) := by
  refine ⟨u.contDiff_normed,u.nonneg_normed,fun t ht => ?_,u.integral_normed⟩
  rw [u.normed_def, u.zero_of_le_dist (by simpa [Real.dist_eq] using ht), zero_div]

theorem problem_e_5_2_b_corrected (hr : 0 < r) (ε : ℝ) (he : 0 < ε) :
    (∫ t, p603_l04 r t) = 1 ∧
    ∃ k, p603_l08 r k ∧ (∫ t, |k t - p603_l04 r t|) < ε := by
  constructor
  · rw [p603_l04, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    field_simp; ring
  let s := r/(1+ε/4)
  have hs : 0 < s := by unfold s; positivity
  have sr : s < r := (div_lt_iff₀ (by positivity : (0:ℝ) < 1+ε/4)).mpr (by nlinarith)
  let u : ContDiffBump (0 : ℝ) := ⟨s,r,hs,sr⟩
  let k := u.normed volume
  let C := 1/(2*s)
  let c := 1/(2*r)
  have K : p603_l08 r k := bumpKernel u
  have L : ∀ t, k t ≤ C := fun t => by
    simpa [Real.volume_real_closedBall hs.le,u,k,C] using
      u.normed_le_div_measure_closedBall_rIn volume t
  have A : c ≤ C := one_div_le_one_div_of_le (by positivity) (by linarith)
  have B : IntervalIntegrable k volume (-r) r := K.1.continuous.intervalIntegrable _ _
  have J : (∫ t in -r..r, k t) = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset, K.2.2.2]
    intro t ht
    have : |t| < r := lt_of_not_ge (fun e => ht (K.2.2.1 t e))
    exact Ioo_subset_Ioc_self (abs_lt.mp this)
  refine ⟨k,K,?_⟩
  have Z (t : ℝ) (ht : t ∉ Icc (-r) r) : |k t - p603_l04 r t| = 0 := by
    have h : r ≤ |t| := le_of_not_gt (fun H => ht (Ioo_subset_Icc_self (abs_lt.mp H)))
    simp [K.2.2.1 _ h,p603_l04,ht]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero Z, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have E : (∫ t in -r..r, |k t - p603_l04 r t|) = ∫ t in -r..r, |k t - c| := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : -r ≤ r)] at ht
    dsimp only; rw [p603_l04, indicator_of_mem ht] <;> rfl
  rw [E]
  have P : IntervalIntegrable (fun t => |k t - c|) volume (-r) r :=
    (K.1.continuous.sub continuous_const).abs.intervalIntegrable _ _
  have Q : IntervalIntegrable (fun t => (2*C-c) - k t) volume (-r) r :=
    intervalIntegrable_const.sub B
  apply (intervalIntegral.integral_mono_on (by linarith) P Q
    (fun t _ => abs_le.mpr ⟨by linarith, by linarith [L t]⟩)).trans_lt
  rw [intervalIntegral.integral_sub intervalIntegrable_const B, J,
    intervalIntegral.integral_const, smul_eq_mul]
  have eq : (r - -r)*(2*C-c) - 1 = ε/2 := by
    unfold C c s; field_simp; ring
  linarith
abbrev SmoothApproximationInMean := @problem_e_5_2_b_corrected

lemma weightedEstimate {l u y η : ℝ} {k : ℝ → ℝ}
    (lu : l ≤ u) (hf : IntervalIntegrable f volume l u)
    (hk : Continuous k) (pos : ∀ t, 0 ≤ k t) (mass : (∫ t in l..u, k t) = 1)
    (close : ∀ t ∈ Icc l u, dist (f t) y ≤ η) :
    dist (∫ t in l..u, f t * k t) y ≤ η := by
  have I := hk.intervalIntegrable l u (μ := volume)
  have H : ‖∫ t in l..u, (f t*k t - y*k t)‖ ≤ ∫ t in l..u, η * k t := by
    refine intervalIntegral.norm_integral_le_of_norm_le lu
      (Eventually.of_forall fun t ht => ?_) (I.const_mul _)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (k t), abs_of_nonneg (pos _), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (close _ (Ioc_subset_Icc_self ht)) (pos _)
  rw [intervalIntegral.integral_sub (hf.mul_continuousOn hk.continuousOn) (I.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mass,
    mul_one,mul_one,← dist_eq_norm] at H
  exact H

private theorem windowLimit (hf : IntervalIntegrable f volume a b) (hx : x ∈ Ioo a b)
    (h : ContinuousWithinAt f (Icc a b) x) (K : ℝ → ℝ → ℝ)
    (w : ∀ r > 0, Continuous (K r) ∧ (∀ t, 0 ≤ K r t) ∧ (∫ t in x-r..x+r, K r t) = 1) :
    Tendsto (fun r => ∫ t in x-r..x+r, f t * K r t) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,d,H⟩ := Metric.continuousWithinAt_iff.mp h _ (half_pos he)
  have P : 0 < min δ (min (x-a) (b-x)) := by
    exact lt_min d (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  filter_upwards [Ioo_mem_nhdsGT P] with r hr
  obtain ⟨l,u⟩ := hr
  obtain ⟨s,t⟩ := lt_min_iff.mp u
  obtain ⟨m,n⟩ := lt_min_iff.mp t
  have sub : Icc (x-r) (x+r) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have I : IntervalIntegrable f volume (x-r) (x+r) :=
    hf.mono_set (by rw [uIcc_of_le (by linarith : x-r ≤ x+r),
      uIcc_of_le (hx.1.trans hx.2).le]; exact sub)
  obtain ⟨c,p,mass⟩ := w r l
  refine lt_of_le_of_lt (weightedEstimate (by linarith) I c p mass (η := ε/2) ?_) (half_lt_self he)
  intro z hz
  refine le_of_lt (H (sub hz) ?_)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hz.1,hz.2]

theorem problem_e_5_2_a (hf : IntervalIntegrable f volume a b) (hx : x ∈ Ioo a b)
    (h : ContinuousWithinAt f (Icc a b) x) :
    Tendsto (fun r => example_6_3_6 f r x) (𝓝[>] 0) (𝓝 (f x)) := by
  have W := windowLimit hf hx h (fun r _ => 1/(2*r)) (by
    intro r hr
    refine ⟨continuous_const,fun _ => by positivity,?_⟩
    rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring)
  simpa only [one_div,example_6_3_6,div_eq_mul_inv,intervalIntegral.integral_mul_const,one_mul] using W
abbrev LocalMeanAtContinuity := @problem_e_5_2_a

theorem problem_e_5_2_c (hf : IntervalIntegrable f volume a b) (hx : x ∈ Ioo a b)
    (h : ContinuousWithinAt f (Icc a b) x) (K : ℝ → ℝ → ℝ) (w : ∀ r > 0, p603_l08 r (K r)) :
    Tendsto (fun r => ∫ t in x-r..x+r, f t * K r (x-t)) (𝓝[>] 0) (𝓝 (f x)) := by
  apply windowLimit hf hx h (fun r t => K r (x-t))
  intro r hr
  obtain ⟨c,p,z,m⟩ := w r hr
  refine ⟨c.continuous.comp (continuous_const.sub continuous_id),fun t => p _,?_⟩
  rw [intervalIntegral.integral_comp_sub_left,show x-(x+r) = -r by ring,
    sub_sub_cancel,intervalIntegral.integral_eq_integral_of_support_subset,m]
  intro t ht
  exact Ioo_subset_Ioc_self (abs_lt.mp (lt_of_not_ge (fun e => ht (z t e))))
abbrev ReflectedSmoothAverage := @problem_e_5_2_c

end
end Zorich.MathematicalAnalysis1.AppendixE
