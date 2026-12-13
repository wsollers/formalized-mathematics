import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremesExamples
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-! §7.4, Exercise 7.4.2(a), PDF 444–445 (printed 422–423).
The factor `1 + 2t` damps the derivative without changing its extreme limits.
Taking `t = (b-a)(x-a)(b-x)` fits both ends without a seam at the midpoint. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set Real
open scoped Topology

noncomputable section

namespace CantorDerivativeProof

private def wave (t : ℝ) := t ^ 2 * sin (1 / t) / (1 + 2 * t)

private theorem wave_zero : HasDerivAt wave 0 0 := by
  have h := example_7_5 (f := fun t => t ^ 2 * sin (1 / t)) (Eventually.of_forall fun t => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (sq_nonneg t) (abs_sin_le_one _))
  have hd := h.2.fun_div (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1)
    (by norm_num)
  unfold wave
  simpa using hd

private theorem wave_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt wave
      (((2 * t + 2 * t ^ 2) * sin (1 / t) - (1 + 2 * t) * cos (1 / t)) /
        (1 + 2 * t) ^ 2) t := by
  have hs := ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) ht.ne').sin
  have hn : 1 + 2 * t ≠ 0 := by positivity
  have hd := ((example_7_2 t).2.fun_mul hs).fun_div
    (((hasDerivAt_id' t).const_mul 2).const_add 1) hn
  refine hd.congr_deriv ?_
  field_simp <;> ring

private theorem wave_bounds {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableAt ℝ wave t ∧ |wave t| ≤ t ^ 2 ∧ |deriv wave t| ≤ 1 := by
  rcases ht.eq_or_lt with h | h
  · subst t
    refine ⟨wave_zero.differentiableAt, ?_, ?_⟩
    · simp [wave]
    · rw [wave_zero.deriv, abs_zero]
      exact zero_le_one
  have hd : 0 < 1 + 2 * t := by positivity
  have hu : 0 ≤ 2 * t + 2 * t ^ 2 := by positivity
  refine ⟨(wave_pos h).differentiableAt, ?_, ?_⟩
  · rw [wave, abs_div, abs_of_pos hd, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact (div_le_self (mul_nonneg (sq_nonneg t) (abs_nonneg _)) (by linarith)).trans
      (mul_le_of_le_one_right (sq_nonneg t) (abs_sin_le_one _))
  · rw [(wave_pos h).deriv, abs_div, abs_of_nonneg (sq_nonneg (1 + 2 * t)),
      div_le_one (sq_pos_of_pos hd)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_pos hd]
    refine (add_le_add (mul_le_of_le_one_right hu (abs_sin_le_one _))
      (mul_le_of_le_one_right hd.le (abs_cos_le_one _))).trans ?_
    nlinarith [sq_nonneg t]

private def clock (a b x : ℝ) := (b - a) * ((x - a) * (b - x))

private def tilt (a b x : ℝ) := (a + b - 2 * x) / (b - a)

variable {a b x : ℝ}

private theorem clock_pos (hx : x ∈ Ioo a b) : 0 < clock a b x :=
  mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

private theorem clock_nonneg (hx : x ∈ Icc a b) : 0 ≤ clock a b x :=
  mul_nonneg (sub_nonneg.mpr (hx.1.trans hx.2))
    (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))

private theorem clock_deriv (a b x : ℝ) :
    HasDerivAt (clock a b) ((b - a) * (a + b - 2 * x)) x := by
  have hi := hasDerivAt_id' x
  exact (((hi.sub_const a).fun_mul (hi.const_sub b)).const_mul (b - a)).congr_deriv (by ring)

private theorem clock_continuous (a b : ℝ) : Continuous (clock a b) :=
  continuous_iff_continuousAt.mpr fun x => (clock_deriv a b x).continuousAt

def gapWave (a b x : ℝ) := wave (clock a b x) / (b - a) ^ 2

abbrev GapWave := gapWave

private theorem gap_deriv (hab : a < b) (hx : x ∈ Icc a b) :
    HasDerivAt (gapWave a b) (deriv wave (clock a b x) * tilt a b x) x := by
  have h := (wave_bounds (clock_nonneg hx)).1.hasDerivAt
  have hn := (sub_pos.mpr hab).ne'
  refine ((h.comp x (clock_deriv a b x)).div_const ((b - a) ^ 2)).congr_deriv ?_
  unfold tilt
  field_simp <;> ring

private theorem gap_bounds (hab : a < b) (hx : x ∈ Icc a b) :
    |gapWave a b x| ≤ (x - a) ^ 2 * (x - b) ^ 2 ∧ |deriv (gapWave a b) x| ≤ 1 := by
  obtain ⟨_, hw, hd⟩ := wave_bounds (clock_nonneg hx)
  have hl := sub_pos.mpr hab
  constructor
  · rw [gapWave, abs_div, abs_of_nonneg (sq_nonneg (b - a)), div_le_iff₀ (sq_pos_of_pos hl)]
    exact hw.trans_eq (by unfold clock; ring)
  · have ht : |tilt a b x| ≤ 1 := by
      rw [tilt, abs_div, abs_of_pos hl, div_le_one hl, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [(gap_deriv hab hx).deriv, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hd

/- Every sufficiently small positive clock value is attained arbitrarily near
either end. This avoids choosing a branch of the inverse quadratic. -/
private theorem clock_left (hab : a < b) : 𝓝[>] (0 : ℝ) ≤ map (clock a b) (𝓝[>] a) := by
  apply Filter.le_def.mpr
  intro S hS
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_map.mp hS)
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hab (mem_Ioi.mp hu))
  have hp := clock_pos (show y ∈ Ioo a b from ⟨hy, (lt_min_iff.mp hy').1⟩)
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨clock a b y, hp, ?_⟩
  intro t ht
  have hz : clock a b a = 0 := by simp [clock]
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hy.le (clock_continuous a b).continuousOn
    (show t ∈ Ioo (clock a b a) (clock a b y) by rwa [hz])
  exact hs (show x ∈ Ioo a u from ⟨hx.1, hx.2.trans (lt_min_iff.mp hy').2⟩)

private theorem clock_right (hab : a < b) : 𝓝[>] (0 : ℝ) ≤ map (clock a b) (𝓝[<] b) := by
  apply Filter.le_def.mpr
  intro S hS
  obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (mem_map.mp hS)
  obtain ⟨y, hy, hy'⟩ := exists_between (max_lt hab (mem_Iio.mp hu))
  have hp := clock_pos (show y ∈ Ioo a b from ⟨(max_lt_iff.mp hy).1, hy'⟩)
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨clock a b y, hp, ?_⟩
  intro t ht
  have hz : clock a b b = 0 := by simp [clock]
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo' hy'.le (clock_continuous a b).continuousOn
    (show t ∈ Ioo (clock a b b) (clock a b y) by rwa [hz])
  exact hs (show x ∈ Ioo u b from ⟨(max_lt_iff.mp hy).2.trans hx.1, hx.2⟩)

private theorem phases {l : Filter ℝ} (hm : 𝓝[>] (0 : ℝ) ≤ map (clock a b) l) (θ : ℝ) :
    ∃ᶠ x in l, sin (1 / clock a b x) = sin θ ∧ cos (1 / clock a b x) = cos θ := by
  have ht : Tendsto (fun n : ℕ => θ + n * (2 * π)) atTop atTop := by
    have h : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_atTop_add_const_left _ θ (h.atTop_mul_const (mul_pos zero_lt_two pi_pos))
  have hf : ∃ᶠ t in 𝓝[>] (0 : ℝ), sin (1 / t) = sin θ ∧ cos (1 / t) = cos θ := by
    apply (tendsto_inv_atTop_nhdsGT_zero.comp ht).frequently
    apply Eventually.frequently
    exact Eventually.of_forall fun n => by
      simp [one_div, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
  exact frequently_map.mp (hf.filter_mono hm)

private theorem slope_cluster {l : Filter ℝ} {z : ℝ} (hab : a < b)
    (hl : l ≤ 𝓝 z) (hi : Ioo a b ∈ l) (hm : 𝓝[>] (0 : ℝ) ≤ map (clock a b) l)
    (hz : clock a b z = 0) {θ : ℝ} (hθ : sin θ = 0) :
    MapClusterPt (↑(-cos θ * tilt a b z) : EReal) l
      (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) := by
  let v (x : ℝ) := -cos θ / (1 + 2 * clock a b x) * tilt a b x
  have hv : ContinuousAt v z := by
    have hn : 1 + 2 * clock a b z ≠ 0 := by simp [hz]
    have hc := (clock_continuous a b).continuousAt (x := z)
    have hd : ContinuousAt (fun x => 1 + 2 * clock a b x) z :=
      continuousAt_const.add (continuousAt_const.mul hc)
    have he : ContinuousAt (tilt a b) z := by
      unfold tilt
      exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div_const _
    exact (continuousAt_const.div hd hn).mul he
  have ht : Tendsto v l (𝓝 (-cos θ * tilt a b z)) := by
    have he : v z = -cos θ * tilt a b z := by simp [v, hz]
    rw [← he]
    exact hv.tendsto.mono_left hl
  refine Chapter05.LimitExtremes.cluster_of_frequent_equality (EReal.tendsto_coe.mpr ht) ?_
  refine ((phases hm θ).and_eventually (eventually_mem_set.mpr hi)).mono ?_
  rintro x ⟨⟨hs, hc⟩, hx⟩
  have hp := clock_pos hx
  have hd : 1 + 2 * clock a b x ≠ 0 := by positivity
  apply congrArg (fun r : ℝ => (r : EReal))
  rw [(gap_deriv hab (Ioo_subset_Icc_self hx)).deriv, (wave_pos hp).deriv, hs, hθ, hc]
  unfold v
  field_simp <;> ring

private theorem slope_limits {l : Filter ℝ} {z : ℝ} (hab : a < b)
    (hl : l ≤ 𝓝 z) (hi : Ioo a b ∈ l) (hm : 𝓝[>] (0 : ℝ) ≤ map (clock a b) l)
    (hz : clock a b z = 0) (he : tilt a b z = 1 ∨ tilt a b z = -1) :
    limsup (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) l = 1 ∧
    liminf (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) l = -1 := by
  have hp := slope_cluster hab hl hi hm hz sin_pi
  have hn := slope_cluster hab hl hi hm hz sin_zero
  have hc : MapClusterPt (1 : EReal) l (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) ∧
      MapClusterPt (-1 : EReal) l (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) := by
    rcases he with h | h
    · simpa [cos_pi, h] using And.intro hp hn
    · simpa [cos_pi, h] using And.intro hn hp
  refine ⟨le_antisymm (limsup_le_of_le (h := ?_)) hc.1.le_limsup,
    le_antisymm hc.2.liminf_le (le_liminf_of_le (h := ?_))⟩
  · filter_upwards [hi] with x hx
    exact EReal.coe_le_coe_iff.mpr (abs_le.mp (gap_bounds hab (Ioo_subset_Icc_self hx)).2).2
  · filter_upwards [hi] with x hx
    simpa only [EReal.coe_neg, EReal.coe_one] using
      EReal.coe_le_coe_iff.mpr (abs_le.mp (gap_bounds hab (Ioo_subset_Icc_self hx)).2).1

theorem gapSigns (hab : a < b) :
    ∀ l ∈ ({𝓝[>] a, 𝓝[<] b} : Set (Filter ℝ)),
      (∃ᶠ x in l, 0 < gapWave a b x) ∧ (∃ᶠ x in l, gapWave a b x < 0) ∧
      (∃ᶠ x in l, gapWave a b x = 0) := by
  intro l hl
  have h : Ioo a b ∈ l ∧ 𝓝[>] (0 : ℝ) ≤ map (clock a b) l := by
    simp only [mem_insert_iff, mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact ⟨Ioo_mem_nhdsGT hab, clock_left hab⟩
    · exact ⟨Ioo_mem_nhdsLT hab, clock_right hab⟩
  have hi : ∀ᶠ x in l, x ∈ Ioo a b := h.1
  have hb := sub_pos.mpr hab
  refine ⟨((phases h.2 (π / 2)).and_eventually hi).mono ?_,
    ((phases h.2 (-(π / 2))).and_eventually hi).mono ?_, (phases h.2 0).mono ?_⟩
  · rintro x ⟨⟨hs, _⟩, hx⟩
    have hp := clock_pos hx
    rw [gapWave, wave, hs, sin_pi_div_two]
    positivity
  · rintro x ⟨⟨hs, _⟩, hx⟩
    have hp := clock_pos hx
    rw [gapWave, wave, hs, sin_neg, sin_pi_div_two, mul_neg, neg_div, neg_div]
    exact neg_neg_of_pos (by positivity)
  · intro x hx
    rw [gapWave, wave, hx.1, sin_zero, mul_zero, zero_div, zero_div]

abbrev GapSigns := @gapSigns

end CantorDerivativeProof

open CantorDerivativeProof

theorem exercise_7_4_2_a {a b : ℝ} (hab : a < b) :
    DifferentiableOn ℝ (gapWave a b) (Icc a b) ∧
    gapWave a b a = 0 ∧ gapWave a b b = 0 ∧
    HasDerivWithinAt (gapWave a b) 0 (Ioi a) a ∧
    HasDerivWithinAt (gapWave a b) 0 (Iio b) b ∧
    (limsup (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) (𝓝[>] a) = 1 ∧
      liminf (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) (𝓝[>] a) = -1) ∧
    (limsup (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) (𝓝[<] b) = 1 ∧
      liminf (fun x => ((deriv (gapWave a b) x : ℝ) : EReal)) (𝓝[<] b) = -1) ∧
    (∀ x ∈ Icc a b, |gapWave a b x| ≤ (x - a) ^ 2 * (x - b) ^ 2 ∧
      |deriv (gapWave a b) x| ≤ 1) := by
  have ha : clock a b a = 0 := by simp [clock]
  have hb : clock a b b = 0 := by simp [clock]
  have hn := (sub_pos.mpr hab).ne'
  have hl := gap_deriv hab (left_mem_Icc.mpr hab.le)
  have hr := gap_deriv hab (right_mem_Icc.mpr hab.le)
  rw [ha, wave_zero.deriv, zero_mul] at hl
  rw [hb, wave_zero.deriv, zero_mul] at hr
  refine ⟨fun _ hx => (gap_deriv hab hx).differentiableAt.differentiableWithinAt,
    by simp [gapWave, ha, wave], by simp [gapWave, hb, wave],
    hl.hasDerivWithinAt, hr.hasDerivWithinAt,
    slope_limits hab nhdsWithin_le_nhds (Ioo_mem_nhdsGT hab) (clock_left hab) ha (.inl ?_),
    slope_limits hab nhdsWithin_le_nhds (Ioo_mem_nhdsLT hab) (clock_right hab) hb (.inr ?_),
    fun _ hx => gap_bounds hab hx⟩
  · rw [tilt, div_eq_iff hn]
    ring
  · rw [tilt, div_eq_iff hn]
    ring

abbrev OscillatingDerivativeOnEachCantorGap := @exercise_7_4_2_a

end

end Bruckner.ElementaryRealAnalysis.Chapter07
