import Hunter.AnIntroductionToRealAnalysis.Chapter04.Derivative
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Filter Topology Set Asymptotics

variable {a b c d : ℝ} {f : ℝ → ℝ}

def residual (f : ℝ → ℝ) (c d h : ℝ) := f (c + h) - f c - d * h

theorem p047_l25 (f : ℝ → ℝ) (c d h : ℝ) :
    f (c + h) = f c + d * h + residual f c d h := by unfold residual; ring

abbrev TangentDecomposition := p047_l25

theorem p047_l31 (f : ℝ → ℝ) (c d : ℝ) :
    HasDerivAt f d c ↔ Tendsto (fun h => residual f c d h / h) (𝓝[≠] 0) (𝓝 0) := by
  have e : (fun h => residual f c d h / h) =ᶠ[𝓝[≠] 0] fun h => quotient f c h - d := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn : h ≠ 0 := hh
    simp [residual, quotient, sub_div, hn]
  rw [definition_4_1, tendsto_congr' e]
  constructor
  · intro h
    simpa using h.sub (tendsto_const_nhds (x := d))
  · intro h
    simpa using h.add (tendsto_const_nhds (x := d))

abbrev NormalizedFirstOrderError := p047_l31

theorem p047_l38 (f : ℝ → ℝ) (c d : ℝ) :
    HasDerivAt f d c ↔ residual f c d =o[𝓝 0] (fun h => h) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  unfold residual
  simp only [smul_eq_mul, mul_comm d]

abbrev FirstOrderLittleO := p047_l38

theorem p047_l49 (hd : HasDerivAt f d c) :
    Tendsto (fun h => |f (c + h) - f c| / |h|) (𝓝[≠] 0) (𝓝 |d|) := by
  simpa only [quotient, abs_div] using ((definition_4_1 _ _ _).mp hd).abs

abbrev LimitingLengthRatio := @p047_l49

theorem p047_l50 (hd : HasDerivAt f d c) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 c, ∀ u v, c ∈ Icc u v → Icc u v ⊆ U →
      |Metric.diam (f '' Icc u v) - |d| * (v - u)| ≤ ε * (v - u) := by
  let L (x : ℝ) := f c + (x - c) * d
  have h : ∀ᶠ x in 𝓝 c, dist (f x) (L x) ≤ ε / 2 * |x - c| := by
    filter_upwards [hd.isLittleO.bound (half_pos he)] with x hx
    rw [Real.dist_eq, show f x - L x = f x - f c - (x - c) * d by unfold L; ring]
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hx
  refine ⟨{x | dist (f x) (L x) ≤ ε / 2 * |x - c|}, h, fun u v hc hu => ?_⟩
  have huv := hc.1.trans hc.2
  have hdist (x : ℝ) (hx : x ∈ Icc u v) (y : ℝ) (hy : y ∈ Icc u v) :
      |x - y| ≤ v - u := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have herr (x : ℝ) (hx : x ∈ Icc u v) : dist (f x) (L x) ≤ ε / 2 * (v - u) :=
    (show dist (f x) (L x) ≤ ε / 2 * |x - c| from hu hx).trans
      (mul_le_mul_of_nonneg_left (hdist x hx c hc) (half_pos he).le)
  have hL (x y : ℝ) : dist (L x) (L y) = |d| * |x - y| := by
    rw [Real.dist_eq, show L x - L y = d * (x - y) by unfold L; ring, abs_mul]
  have hb : ∀ p ∈ f '' Icc u v, ∀ q ∈ f '' Icc u v, dist p q ≤ (|d| + ε) * (v - u) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hp := mul_le_mul_of_nonneg_left (hdist x hx y hy) (abs_nonneg d)
    rw [← hL] at hp
    have hy' := herr y hy
    rw [dist_comm] at hy'
    linarith [dist_triangle (f x) (L x) (f y), dist_triangle (L x) (L y) (f y), herr x hx]
  have hm := Metric.diam_le_of_forall_dist_le
    (mul_nonneg (add_nonneg (abs_nonneg d) he.le) (sub_nonneg.mpr huv)) hb
  have hv := right_mem_Icc.mpr huv
  have h₁ := left_mem_Icc.mpr huv
  have h₂ := Metric.dist_le_diam_of_mem (Metric.isBounded_iff.mpr ⟨_, hb⟩)
    (mem_image_of_mem f hv) (mem_image_of_mem f h₁)
  have h₃ := herr v hv
  rw [dist_comm] at h₃
  have h₄ := hL v u
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h₄
  apply abs_le.mpr
  constructor
  · linarith [dist_triangle (L v) (f v) (L u), dist_triangle (f v) (f u) (L u), herr u h₁]
  · linarith

abbrev ShortIntervalDiameterEstimate := @p047_l50

theorem p047_l51 (hd : HasDerivAt f d c) :
    (|d| < 1 → ∀ᶠ h in 𝓝[≠] (0 : ℝ), |f (c + h) - f c| < |h|) ∧
    (1 < |d| → ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < |f (c + h) - f c|) := by
  constructor
  · intro h
    filter_upwards [(p047_l49 hd).eventually (gt_mem_nhds h), self_mem_nhdsWithin] with t ht hn
    simpa using (div_lt_iff₀ (abs_pos.mpr (show t ≠ 0 from hn))).mp ht
  · intro h
    filter_upwards [(p047_l49 hd).eventually (lt_mem_nhds h), self_mem_nhdsWithin] with t ht hn
    simpa using (lt_div_iff₀ (abs_pos.mpr (show t ≠ 0 from hn))).mp ht

abbrev LocalRadialStretchOrShrink := @p047_l51

theorem p047_l52 (hd : HasDerivAt f d c) :
    (|d| < 1 → ∃ U ∈ 𝓝 c, ∀ u v, u < v → c ∈ Icc u v → Icc u v ⊆ U →
      Metric.diam (f '' Icc u v) < v - u) ∧
    (1 < |d| → ∃ U ∈ 𝓝 c, ∀ u v, u < v → c ∈ Icc u v → Icc u v ⊆ U →
      v - u < Metric.diam (f '' Icc u v)) := by
  constructor
  · intro h
    obtain ⟨U, hu, he⟩ := p047_l50 hd (half_pos (sub_pos.mpr h))
    refine ⟨U, hu, fun u v huv hc hs => ?_⟩
    linarith [(abs_le.mp (he u v hc hs)).2, mul_pos (sub_pos.mpr h) (sub_pos.mpr huv)]
  · intro h
    obtain ⟨U, hu, he⟩ := p047_l50 hd (half_pos (sub_pos.mpr h))
    refine ⟨U, hu, fun u v huv hc hs => ?_⟩
    linarith [(abs_le.mp (he u v hc hs)).1, mul_pos (sub_pos.mpr h) (sub_pos.mpr huv)]

abbrev IntervalContractionOrExpansion := @p047_l52

def expansion (f : ℝ → ℝ) (a b c d : ℝ) :=
  ∃ r : ℝ → ℝ, (∀ h ∈ Ioo (a - c) (b - c), f (c + h) = f c + d * h + r h) ∧
    Tendsto (fun h => r h / h) (𝓝[≠] 0) (𝓝 0)

lemma expansion_iff (hc : c ∈ Ioo a b) : expansion f a b c d ↔ HasDerivAt f d c := by
  rw [p047_l31]
  constructor
  · rintro ⟨r, he, ht⟩
    apply ht.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (sub_neg.mpr hc.1) (sub_pos.mpr hc.2))] with h hh
    unfold residual
    rw [he h hh]
    ring
  · exact fun ht => ⟨_, fun h _ => p047_l25 f c d h, ht⟩

theorem proposition_4_10 (f : ℝ → ℝ) (hc : c ∈ Ioo a b) :
    (DifferentiableAt ℝ f c ↔ ∃ d, expansion f a b c d) ∧
    ∀ d, expansion f a b c d → d = deriv f c :=
  ⟨⟨fun h => ⟨_, (expansion_iff hc).mpr h.hasDerivAt⟩,
     fun ⟨_, h⟩ => ((expansion_iff hc).mp h).differentiableAt⟩,
    fun _ h => ((expansion_iff hc).mp h).deriv.symm⟩

abbrev ExistenceAndSlopeOfExpansion := @proposition_4_10

theorem example_4_11 (c : ℝ) :
    (∀ h, (c + h) ^ 2 = c ^ 2 + (2 * c) * h + h ^ 2) ∧
    Tendsto (fun h : ℝ => h ^ 2 / h ^ 2) (𝓝[≠] 0) (𝓝 1) :=
  ⟨fun h => by ring, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun h hh =>
    (div_self (pow_ne_zero 2 (show h ≠ 0 from hh))).symm)⟩

abbrev QuadraticSquareError := example_4_11

theorem example_4_12 (hc : c ≠ 0) :
    (∀ h, c + h ≠ 0 → 1 / (c + h) = 1 / c - 1 / c ^ 2 * h + h ^ 2 / (c ^ 2 * (c + h))) ∧
    Tendsto (fun h => (h ^ 2 / (c ^ 2 * (c + h))) / h ^ 2) (𝓝[≠] 0) (𝓝 (1 / c ^ 3)) := by
  constructor
  · intro h hh
    field_simp
    <;> ring
  · have h : ContinuousAt (fun t : ℝ => 1 / (c ^ 2 * (c + t))) 0 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        (by simp [hc])
    have ht := h.tendsto
    simp only [add_zero, ← pow_succ] at ht
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm (t ^ 2)]
    simp [hn]

abbrev QuadraticReciprocalError := @example_4_12

end Hunter.AnIntroductionToRealAnalysis.Chapter04
