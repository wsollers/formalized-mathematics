import Hunter.AnIntroductionToRealAnalysis.Chapter04.MeanValue
import Hunter.AnIntroductionToRealAnalysis.Chapter04.Inverse

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Set Filter Topology Chapter02

theorem example_4_32 :
    StrictMono (fun x : ℝ => x ^ 3) ∧ deriv (fun x : ℝ => x ^ 3) 0 = 0 :=
  ⟨cubeStrict, by simpa using (hasDerivAt_pow 3 (0 : ℝ)).deriv⟩

abbrev StrictIncreaseWithStationaryPoint := example_4_32

theorem p056_l47 {f : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousAt (deriv f) c) (hp : 0 < deriv f c) :
    ∃ a b, c ∈ Ioo a b ∧ (∀ x ∈ Ioo a b, 0 < deriv f x) ∧ StrictMonoOn f (Ioo a b) := by
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.preimage_mem_nhds
    (Ioi_mem_nhds hp))
  have h (x : ℝ) (hx : x ∈ Ioo a b) : 0 < deriv f x := hs hx
  exact ⟨a, b, hab, h, strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (differentiableAt_of_deriv_ne_zero (h x hx).ne').continuousAt.continuousWithinAt)
    (fun x hx => h x (interior_subset hx))⟩

abbrev LocalIncreaseByContinuousDerivative := @p056_l47

lemma localDecrease {f : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousAt (deriv f) c) (hp : deriv f c < 0) :
    ∃ a b, c ∈ Ioo a b ∧ StrictAntiOn f (Ioo a b) := by
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.preimage_mem_nhds
    (Iio_mem_nhds hp))
  have h (x : ℝ) (hx : x ∈ Ioo a b) : deriv f x < 0 := hs hx
  exact ⟨a, b, hab, strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx => (differentiableAt_of_deriv_ne_zero (h x hx).ne).continuousAt.continuousWithinAt)
    (fun x hx => h x (interior_subset hx))⟩

def tilt (x : ℝ) := x / 2 + ripple x

lemma tiltZero : HasDerivAt tilt (1 / 2) 0 :=
  (((hasDerivAt_id' (0 : ℝ)).div_const 2).add example_4_9.1).congr_deriv (add_zero _)

theorem p057_l12 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt tilt (1 / 2 - Real.cos (1 / x) + 2 * x * Real.sin (1 / x)) x ∧
    ContinuousAt (deriv tilt) x := by
  have h (t : ℝ) (ht : t ≠ 0) :
      HasDerivAt tilt (1 / 2 - Real.cos (1 / t) + 2 * t * Real.sin (1 / t)) t :=
    (((hasDerivAt_id' t).div_const 2).add (example_4_9.2.1 t ht)).congr_deriv (by ring)
  have hc : ContinuousAt (fun t => 1 / 2 - Real.cos (1 / t) + 2 * t * Real.sin (1 / t)) x := by
    have hi : ContinuousAt (fun t : ℝ => 1 / t) x :=
      continuousAt_const.div continuousAt_id hx
    exact (continuousAt_const.sub (Real.continuous_cos.continuousAt.comp hi)).add ((continuousAt_const.mul continuousAt_id).mul (Real.continuous_sin.continuousAt.comp hi))
  exact ⟨h x hx, hc.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono fun y hy => (h y hy).deriv)⟩

abbrev TiltedDerivativeOffOrigin := @p057_l12

theorem p057_l21 (U : Set ℝ) (hu : U ∈ 𝓝 (0 : ℝ)) :
    ∃ x ∈ U, 0 < x ∧ deriv tilt x < 0 ∧ ∃ a b, x ∈ Ioo a b ∧ StrictAntiOn tilt (Ioo a b) := by
  obtain ⟨i, hi⟩ := ((sample_tendsto 0).eventually (mem_nhdsWithin_of_mem_nhds hu)).exists
  have hx : 0 < sample 0 i := by
    have ht : 0 < Chapter01.counting i := zero_lt_one.trans_le (Chapter01.one_le_counting i)
    unfold sample phase
    positivity
  have hd : deriv tilt (sample 0 i) < 0 := by
    have hd := (((hasDerivAt_id' (sample 0 i)).div_const 2).add
      (example_4_9.2.2 (sample 0 i)).hasDerivAt).deriv
    change deriv tilt (sample 0 i) = 1 / 2 + deriv ripple (sample 0 i) at hd
    rw [hd, rippleSample le_rfl Real.sin_zero]
    norm_num
  exact ⟨_, hi, hx, hd, localDecrease (p057_l12 hx.ne').2 hd⟩

abbrev NegativeSlopesArbitrarilyClose := p057_l21

lemma reversalPair {a b : ℝ} (h : (0 : ℝ) ∈ Ioo a b) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < b ∧ tilt q < tilt p := by
  obtain ⟨p, hp, hp0, _, l, u, hpu, hm⟩ := p057_l21 _ (isOpen_Ioo.mem_nhds h)
  obtain ⟨q, hpq, hq⟩ := exists_between (lt_min hp.2 hpu.2)
  exact ⟨p, q, hp0, hpq, (lt_min_iff.mp hq).1,
    hm hpu ⟨hpu.1.trans hpq, (lt_min_iff.mp hq).2⟩ hpq⟩

theorem example_4_33 :
    Differentiable ℝ tilt ∧ HasDerivAt tilt (1 / 2) 0 ∧ ¬ ContinuousAt (deriv tilt) 0 ∧
    ∀ U ∈ 𝓝 (0 : ℝ), ¬ MonotoneOn tilt U := by
  have h (U : Set ℝ) (hu : U ∈ 𝓝 (0 : ℝ)) : ¬ MonotoneOn tilt U := by
    intro hm
    obtain ⟨a, b, h, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨p, q, hp, hpq, hq, ht⟩ := reversalPair h
    exact ht.not_ge (hm (hs ⟨h.1.trans hp, hpq.trans hq⟩)
      (hs ⟨h.1.trans (hp.trans hpq), hq⟩) hpq.le)
  refine ⟨fun x => ?_, tiltZero, ?_, h⟩
  · by_cases hx : x = 0
    · subst x; exact tiltZero.differentiableAt
    · exact (p057_l12 hx).1.differentiableAt
  · intro hc
    obtain ⟨a, b, h0, _, hm⟩ := p056_l47 hc (by rw [tiltZero.deriv]; norm_num)
    exact h _ (isOpen_Ioo.mem_nhds h0) hm.monotoneOn

abbrev PositiveSlopeWithoutLocalIncrease := example_4_33

theorem p047_l53_counterexample :
    HasDerivAt tilt (1 / 2) 0 ∧ HasDerivAt (-tilt) (-(1 / 2)) 0 ∧
    ∀ U ∈ 𝓝 (0 : ℝ), ∃ r > 0, Icc (-r) r ⊆ U ∧
      ¬ IsMaxOn tilt (Icc (-r) r) r ∧ ¬ IsMinOn (-tilt) (Icc (-r) r) r := by
  refine ⟨tiltZero, tiltZero.neg, fun U hu => ?_⟩
  obtain ⟨a, b, h, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have h' : (0 : ℝ) ∈ Ioo a (min b (-a)) := ⟨h.1, lt_min h.2 (neg_pos.mpr h.1)⟩
  obtain ⟨p, q, hp, hpq, hq, ht⟩ := reversalPair h'
  have hm : p ∈ Icc (-q) q := ⟨by linarith, hpq.le⟩
  obtain ⟨hb, ha⟩ := lt_min_iff.mp hq
  exact ⟨q, hp.trans hpq, fun x hx => hs ⟨by linarith [hx.1], hx.2.trans_lt hb⟩,
    fun he => ht.not_ge (isMaxOn_iff.mp he p hm),
    fun he => (neg_lt_neg ht).not_ge (isMinOn_iff.mp he p hm)⟩

abbrev EndpointOrientationFailure := p047_l53_counterexample

theorem p047_l53_corrected {f : ℝ → ℝ} {c : ℝ} (hc : ContinuousAt (deriv f) c) :
    (0 < deriv f c → ∃ U ∈ 𝓝 c, ∀ l r, l ≤ r → Icc l r ⊆ U →
      IsMinOn f (Icc l r) l ∧ IsMaxOn f (Icc l r) r) ∧
    (deriv f c < 0 → ∃ U ∈ 𝓝 c, ∀ l r, l ≤ r → Icc l r ⊆ U →
      IsMaxOn f (Icc l r) l ∧ IsMinOn f (Icc l r) r) := by
  constructor
  · intro hp
    obtain ⟨a, b, h, _, hm⟩ := p056_l47 hc hp
    refine ⟨_, isOpen_Ioo.mem_nhds h, fun l r hlr hs => ?_⟩
    exact ⟨fun x hx => hm.monotoneOn (hs (left_mem_Icc.mpr hlr)) (hs hx) hx.1,
      fun x hx => hm.monotoneOn (hs hx) (hs (right_mem_Icc.mpr hlr)) hx.2⟩
  · intro hn
    obtain ⟨a, b, h, hm⟩ := localDecrease hc hn
    refine ⟨_, isOpen_Ioo.mem_nhds h, fun l r hlr hs => ?_⟩
    exact ⟨fun x hx => hm.antitoneOn (hs (left_mem_Icc.mpr hlr)) (hs hx) hx.1,
      fun x hx => hm.antitoneOn (hs hx) (hs (right_mem_Icc.mpr hlr)) hx.2⟩

abbrev EndpointOrientationWithContinuousDerivative := @p047_l53_corrected

end Hunter.AnIntroductionToRealAnalysis.Chapter04
