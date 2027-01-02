import Kinsey.TopologyOfSurfaces.Chapter11.Contours
import Kinsey.TopologyOfSurfaces.Chapter11.Turns

/-! The winding integral of a closed curve counts its turns about a point. It is a whole
number, is constant on connected sets which miss the curve, and is zero far away. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Green
open Complex Metric Set MeasureTheory Filter Topology
open scoped Real
noncomputable section

variable {γ : ℝ → ℂ}

lemma ClosedCurve.gap (h : ClosedCurve γ) {z : ℂ} (hz : z ∉ trace γ) :
    ∃ δ > 0, ∀ w ∈ ball z δ, ∀ t ∈ Icc (0:ℝ) 1, δ ≤ ‖γ t - w‖ := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_ball.mem_iff.mp
    (h.trace_compact.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨r/2,half_pos hr,fun w hw t ht => ?_⟩
  by_contra! k
  refine sub (?_ : γ t ∈ ball z r) ⟨t,ht,rfl⟩
  have a := mem_ball.mp hw
  rw [mem_ball]
  calc dist (γ t) z ≤ dist (γ t) w + dist w z := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add (by rwa [dist_eq_norm]) a
    _ = r := add_halves r

lemma ClosedCurve.measurable (h : ClosedCurve γ) (z : ℂ) :
    Measurable fun t => deriv γ t / (γ t - z) :=
  (measurable_deriv γ).div (h.cont.measurable.sub_const z)

/-- Near a point off the curve the winding integrand has a uniform bound. -/
lemma ClosedCurve.small (h : ClosedCurve γ) : ∃ B, 0 ≤ B ∧ ∀ {z : ℂ} {δ : ℝ}, 0 < δ →
    (∀ t ∈ Icc (0:ℝ) 1, δ ≤ ‖γ t - z‖) →
      ∀ᵐ t, t ∈ Ioc (0:ℝ) 1 → ‖deriv γ t / (γ t - z)‖ ≤ B/δ := by
  obtain ⟨B,hB,speed⟩ := h.bound
  refine ⟨B,hB,fun {z δ} pos far => ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp speed] with t ht k
  rw [norm_div]
  exact div_le_div₀ hB (ht k) pos (far t (Ioc_subset_Icc_self k))

lemma ClosedCurve.integrand (h : ClosedCurve γ) {z : ℂ} (hz : z ∉ trace γ) :
    IntervalIntegrable (fun t => deriv γ t / (γ t - z)) volume 0 1 := by
  obtain ⟨B,-,small⟩ := h.small
  obtain ⟨δ,pos,far⟩ := h.gap hz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Measure.integrableOn_of_bounded (by simp) (h.measurable z).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (small pos (far z (mem_ball_self pos))))

/-- A continuous logarithm has the expected derivative. -/
lemma log_lift {f L : ℝ → ℂ} {t : ℝ} {d : ℂ} (hf : HasDerivAt f d t) (hL : ContinuousAt L t)
    (e : ∀ᶠ s in 𝓝 t, exp (L s) = f s) : HasDerivAt L (d / f t) t := by
  have e0 := e.self_of_nhds
  have f0 : f t ≠ 0 := e0 ▸ exp_ne_zero _
  have q : HasDerivAt (fun s => L t + log (f s / f t)) (d / f t) t := by
    have a := (hf.div_const (f t)).clog_real (by rw [div_self f0]; exact one_mem_slitPlane)
    rw [div_self f0,div_one] at a
    exact a.const_add _
  refine q.congr_of_eventuallyEq ?_
  have near : ∀ᶠ s in 𝓝 t, ‖L s - L t‖ < π := by
    refine ((hL.sub continuousAt_const).norm).eventually_lt_const ?_
    change ‖L t - L t‖ < π
    rw [sub_self,norm_zero]; exact Real.pi_pos
  filter_upwards [e,near] with s hs k
  have im := abs_lt.mp ((abs_im_le_norm (L s - L t)).trans_lt k)
  rw [← hs,← e0,← exp_sub,log_exp im.1 im.2.le,add_sub_cancel]

/-- The winding integral is the number of turns of the curve about the point. -/
theorem ClosedCurve.turns (h : ClosedCurve γ) {z : ℂ} (hz : z ∉ trace γ) :
    ∃ k : ℤ, Turns (fun t => γ t - z) k ∧ wind γ z = k := by
  obtain ⟨S,hS,smooth⟩ := h.smooth
  obtain ⟨k,hk,-⟩ := p230_l22 ⟨fun t => γ t - z,
      (h.cont.comp continuous_subtype_val).sub continuous_const⟩
    (fun t e => hz ⟨t,t.2,sub_eq_zero.mp e⟩) (congrArg (· - z) h.closed)
  refine ⟨k,hk,?_⟩
  obtain ⟨-,L,hL,hk⟩ := hk
  let M (t : ℝ) : ℂ := L (projIcc 0 1 zero_le_one t)
  have hM : Continuous M := L.continuous.comp continuous_projIcc
  have eM {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : exp (M t) = γ t - z := by
    change exp (L (projIcc 0 1 zero_le_one t)) = _
    rw [projIcc_of_mem _ ht]; exact hL _
  have step := integral_eq_of_hasDerivAt_off_countable_of_le M _ zero_le_one hS hM.continuousOn
    (fun t ht => log_lift ((smooth t ht).hasDerivAt.sub_const z) hM.continuousAt
      (by filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with s hs using eM (Ioo_subset_Icc_self hs)))
    (h.integrand hz)
  have m0 : M 0 = L 0 := congrArg L (projIcc_left (h := zero_le_one))
  have m1 : M 1 = L 1 := congrArg L (projIcc_right (h := zero_le_one))
  rw [wind,step,m0,m1,hk]
  unfold period
  have p0 : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [I_ne_zero]

lemma ClosedCurve.wind_iff (h : ClosedCurve γ) {z : ℂ} (hz : z ∉ trace γ) {k : ℤ} :
    wind γ z = k ↔ Turns (fun t => γ t - z) k := by
  obtain ⟨m,hm,e⟩ := h.turns hz
  rw [e,Int.cast_inj]
  refine ⟨fun k => k ▸ hm,fun hk => ?_⟩
  obtain ⟨n,-,u⟩ := p230_l22 ⟨fun t => γ t - z,
      (h.cont.comp continuous_subtype_val).sub continuous_const⟩
    (fun t e => hz ⟨t,t.2,sub_eq_zero.mp e⟩) (congrArg (· - z) h.closed)
  exact (u m hm).trans (u k hk).symm

lemma ClosedCurve.wind_cont (h : ClosedCurve γ) : ContinuousOn (wind γ) (trace γ)ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt (continuousAt_const.mul ?_)
  obtain ⟨B,-,small⟩ := h.small
  obtain ⟨δ,pos,far⟩ := h.gap hz
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B/δ)
    (.of_forall fun w => (h.measurable w).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
  · filter_upwards [ball_mem_nhds z pos] with w hw
    rw [uIoc_of_le zero_le_one]
    exact small pos (far w hw)
  · refine .of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have n : γ t - z ≠ 0 := fun e => hz ⟨t,Ioc_subset_Icc_self ht,sub_eq_zero.mp e⟩
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) n

lemma ClosedCurve.wind_const (h : ClosedCurve γ) {S : Set ℂ} (hS : IsPreconnected S)
    (off : S ⊆ (trace γ)ᶜ) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) : wind γ z = wind γ w := by
  have d : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range
  obtain ⟨k,-,e⟩ := h.turns (off hz)
  obtain ⟨m,-,e'⟩ := h.turns (off hw)
  have r := hS.constant_of_mapsTo d (f := fun z => (wind γ z).re)
    (continuous_re.comp_continuousOn (h.wind_cont.mono off)) (fun x hx => by
      obtain ⟨n,-,en⟩ := h.turns (off hx)
      exact ⟨n,by simp [en]⟩) hz hw
  change (wind γ z).re = (wind γ w).re at r
  rw [e,e',intCast_re,intCast_re] at r
  rw [e,e',Int.cast_inj.mp r]

/-- A curve does not wind around points far away. -/
lemma ClosedCurve.wind_far (h : ClosedCurve γ) :
    ∃ R, ∀ z, R < ‖z‖ → z ∉ trace γ ∧ wind γ z = 0 := by
  obtain ⟨B,hB,small⟩ := h.small
  obtain ⟨M,hM⟩ := h.trace_compact.isBounded.subset_closedBall 0
  refine ⟨M+B+1,fun z hz => ?_⟩
  have far (t) (ht : t ∈ Icc (0:ℝ) 1) : B+1 ≤ ‖γ t - z‖ := by
    have a := mem_closedBall_zero_iff.mp (hM ⟨t,ht,rfl⟩)
    have b := norm_sub_norm_le z (γ t)
    rw [norm_sub_rev] at b
    linarith
  have pos : 0 < B+1 := by linarith
  have off : z ∉ trace γ := by
    rintro ⟨t,ht,e⟩
    have := far t ht
    rw [e,sub_self,norm_zero] at this
    linarith
  obtain ⟨k,-,e⟩ := h.turns off
  refine ⟨off,?_⟩
  have a : ‖∫ t in (0:ℝ)..1, deriv γ t / (γ t - z)‖ ≤ B/(B+1) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := B/(B+1)) (a := 0) (b := 1)
      (f := fun t => deriv γ t / (γ t - z)) (by
        rw [uIoc_of_le zero_le_one]; exact small pos far)
    simpa using this
  have b : ‖wind γ z‖ < 1 := by
    have n : ‖(2*π*I : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv,norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    rw [wind,norm_mul]
    calc _ ≤ 1 * (B/(B+1)) := mul_le_mul n a (norm_nonneg _) zero_le_one
      _ < 1 := by rw [one_mul,div_lt_one pos]; linarith
  rw [e,Complex.norm_intCast] at b
  have : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast b)
  rw [e,this,Int.cast_zero]

/-- The same curve run backwards. -/
def back (γ : ℝ → ℂ) (t : ℝ) : ℂ := γ (1-t)

lemma back_deriv (t : ℝ) : deriv (back γ) t = -deriv γ (1-t) :=
  deriv_comp_const_sub (f := γ) 1 t

lemma ClosedCurve.back (h : ClosedCurve γ) : ClosedCurve (back γ) := by
  obtain ⟨S,hS,smooth⟩ := h.smooth
  obtain ⟨B,hB⟩ := h.speed
  have flip {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 1-t ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨h.cont.comp (by fun_prop),⟨(fun t => 1-t) '' S,hS.image _,fun t ht => ?_⟩,
    ⟨B,fun t ht => ?_⟩,?_⟩
  · refine DifferentiableAt.comp t (smooth _ ⟨flip ht.1,fun k => ht.2 ⟨_,k,by ring⟩⟩) (by fun_prop)
  · rw [back_deriv,norm_neg]; exact hB _ (flip ht)
  · change γ (1-0) = γ (1-1)
    rw [sub_zero,sub_self]; exact h.closed.symm

lemma back_trace : trace (back γ) = trace γ := by
  ext z
  constructor <;> rintro ⟨t,ht,rfl⟩
  · exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  · exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by change γ (1-(1-t)) = _; rw [sub_sub_cancel]⟩

lemma back_wind (z : ℂ) : wind (back γ) z = -wind γ z := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => deriv γ t / (γ t - z)) 1
  rw [sub_self,sub_zero] at e
  rw [wind,wind,← mul_neg,← e,← intervalIntegral.integral_neg]
  refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
  change deriv (Green.back γ) t / (γ (1-t) - z) = -(deriv γ (1-t) / (γ (1-t) - z))
  rw [back_deriv,neg_div]

end
end Kinsey.TopologyOfSurfaces.Chapter11.Green
