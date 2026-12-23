import Zorich.MathematicalAnalysis2.Chapter09.ProgressionTopology

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric MeasureTheory
open Zorich.MathematicalAnalysis1.Chapter06

variable {a b p : ℝ}

-- PDF 31:18–21. The text starts with [0,1] and concludes with [a,b].
-- Prove the comparison on every nondegenerate compact interval.
def functionDistance (p : ℝ) (f g : SegmentFunction a b) :=
  p020_l40 a b p (onSegment f) (onSegment g)

private def powerDifference (p : ℝ) (f g : SegmentFunction a b) (t : ℝ) :=
  |(onSegment f - onSegment g) t| ^ p

private lemma powerContinuous (positive : 0 < p) (f g : SegmentFunction a b) :
    ContinuousOn (powerDifference p f g) (Icc a b) :=
  ((onSegment_continuous f).sub (onSegment_continuous g)).abs.rpow_const
    (fun _ _ => Or.inr positive.le)

private lemma powerAt (p : ℝ) (f g : SegmentFunction a b) (t : Icc a b) :
    powerDifference p f g t.val = |f t - g t| ^ p := by
  simp only [powerDifference, Pi.sub_apply, onSegment_value]

-- The constant bound on the integrand gives the comparison
-- dₚ(f,g) ≤ (b−a)^(1/p) d∞(f,g).
theorem p031_l18 (interval : a < b) (hp : 1 ≤ p) (f g : SegmentFunction a b) :
    functionDistance p f g ≤ (b-a) ^ (1/p) * dist f g := by
  have positive := zero_lt_one.trans_le hp
  have integrable : IntervalIntegrable (powerDifference p f g) volume a b :=
    (powerContinuous positive f g).intervalIntegrable_of_Icc interval.le
  have small : (∫ t in a..b, powerDifference p f g t) ≤ (b-a) * (dist f g) ^ p := by
    have estimate (t : ℝ) (inside : t ∈ Icc a b) : powerDifference p f g t ≤ dist f g ^ p := by
      rw [powerAt p f g ⟨t,inside⟩]
      exact Real.rpow_le_rpow (abs_nonneg _) ((p020_l24 interval.le f g).2 ⟨_,rfl⟩) positive.le
    simpa using intervalIntegral.integral_mono_on interval.le integrable
      (intervalIntegrable_const (c := dist f g ^ p)) estimate
  have nonneg (t) (_ : t ∈ Icc a b) : 0 ≤ powerDifference p f g t :=
    Real.rpow_nonneg (abs_nonneg _) _
  have bound := Real.rpow_le_rpow (intervalIntegral.integral_nonneg interval.le nonneg)
    small (inv_nonneg.mpr positive.le)
  rw [Real.mul_rpow (sub_nonneg.mpr interval.le) (Real.rpow_nonneg dist_nonneg _),
    Real.rpow_rpow_inv dist_nonneg positive.ne'] at bound
  rw [← one_div] at bound
  exact bound

-- A spike has height one at the left endpoint and decreases linearly
-- to zero in a short interval of length h.
private def spike (a b h : ℝ) : SegmentFunction a b :=
  ⟨fun t => max 0 (1-(t.val-a)/h), by fun_prop⟩

private lemma spikeEstimate (positive : 0 < p) {h : ℝ} (width : 0 < h) (fits : a+h ≤ b) :
    functionDistance p (spike a b h) 0 ≤ h ^ (1/p) := by
  let power := powerDifference p (spike a b h) 0
  have continuous : ContinuousOn power (Icc a b) := powerContinuous positive _ _
  have nonneg (t) (_ : t ∈ Icc a b) : 0 ≤ power t := Real.rpow_nonneg (abs_nonneg _) _
  have left : a ≤ a+h := le_add_of_nonneg_right width.le
  have first : IntervalIntegrable power volume a (a+h) :=
    (continuous.mono (Icc_subset_Icc_right fits)).intervalIntegrable_of_Icc left
  have second : IntervalIntegrable power volume (a+h) b :=
    (continuous.mono (Icc_subset_Icc_left left)).intervalIntegrable_of_Icc fits
  have formula (t : ℝ) (inside : t ∈ Icc a b) :
      power t = max 0 (1-(t-a)/h) ^ p := by
    unfold power
    rw [powerAt p _ _ ⟨t, inside⟩, ContinuousMap.zero_apply, sub_zero]
    exact congrArg (fun s : ℝ => s ^ p) (abs_of_nonneg (le_max_left _ _))
  have front : (∫ t in a..a+h, power t) ≤ h := by
    have bounded (t) (inside : t ∈ Icc a (a+h)) : power t ≤ 1 := by
      rw [formula t (Icc_subset_Icc_right fits inside)]
      exact Real.rpow_le_one (le_max_left _ _) (max_le zero_le_one
        (sub_le_self _ (div_nonneg (sub_nonneg.mpr inside.1) width.le))) positive.le
    simpa using intervalIntegral.integral_mono_on left first
      (intervalIntegrable_const (c := (1 : ℝ))) bounded
  have tail : (∫ t in a+h..b, power t) = 0 := by
    have vanishes : EqOn power (fun _ => 0) (uIcc (a+h) b) := by
      rw [uIcc_of_le fits]
      intro t inside
      have past : 1 ≤ (t-a)/h := (one_le_div width).mpr (by linarith [inside.1])
      rw [formula t (Icc_subset_Icc_left left inside), max_eq_left (sub_nonpos.mpr past),
        Real.zero_rpow positive.ne']
    simpa using intervalIntegral.integral_congr (μ := volume) vanishes
  have integral : (∫ t in a..b, power t) ≤ h := by
    rw [← intervalIntegral.integral_add_adjacent_intervals first second, tail, add_zero]
    exact front
  exact Real.rpow_le_rpow (intervalIntegral.integral_nonneg (left.trans fits) nonneg)
    integral (one_div_pos.mpr positive).le

theorem p031_l20 (interval : a < b) (hp : 1 ≤ p) {r : ℝ} (radius : 0 < r) :
    ∃ f : SegmentFunction a b, functionDistance p f 0 < r ∧ 1 ≤ dist f 0 := by
  have positive := zero_lt_one.trans_le hp
  let h := min (b-a) (r^p/2)
  have width : 0 < h := lt_min (sub_pos.mpr interval) (by positivity)
  have fits : a+h ≤ b := by linarith [show h ≤ b-a from min_le_left _ _]
  have small : h < r^p := (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  refine ⟨spike a b h, (spikeEstimate positive width fits).trans_lt ?_, ?_⟩
  · have estimate := Real.rpow_lt_rpow width.le small (inv_pos.mpr positive)
    rwa [Real.rpow_rpow_inv radius.le positive.ne', ← one_div] at estimate
  · let left : Icc a b := ⟨a,left_mem_Icc.mpr interval.le⟩
    have bound := (p020_l24 interval.le (spike a b h) 0).2 ⟨left,rfl⟩
    simpa [left, spike] using bound

theorem exercise_9_2_3_b (interval : a < b) (hp : 1 ≤ p) :
    p031_l14 (metricOpens (functionDistance (a := a) (b := b) p))
      (metricOpens (dist : SegmentFunction a b → SegmentFunction a b → ℝ)) := by
  constructor
  · intro G opened f member
    obtain ⟨r, positive, sub⟩ := opened f member
    have factor : 0 < (b-a) ^ (1/p) := Real.rpow_pos_of_pos (sub_pos.mpr interval) _
    refine ⟨_, div_pos positive factor, ?_⟩
    intro g near
    apply sub
    exact (p031_l18 interval hp g f).trans_lt ((lt_div_iff₀' factor).mp near)
  · intro reverse
    let G := ball (0 : SegmentFunction a b) 1
    have opened : G ∈ metricOpens dist := (definition_9_1_3 G).mp (p022_l29 _ _)
    obtain ⟨r, positive, sub⟩ := reverse opened 0 (mem_ball_self zero_lt_one)
    obtain ⟨f, small, large⟩ := p031_l20 interval hp positive
    exact large.not_gt (mem_ball.mp (sub small))

abbrev IntegralDistanceBound := @p031_l18
abbrev NarrowSpike := @p031_l20
abbrev UniformTopologyStronger := @exercise_9_2_3_b

end
end Zorich.MathematicalAnalysis2.Chapter09
