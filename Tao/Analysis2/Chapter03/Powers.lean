import Tao.Analysis2.Chapter03.PowerLimit
import Tao.Analysis2.Chapter03.LimitTests

/-! §3.2. Powers on the closed unit segment and limits from the left (PDF 57–59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology

theorem example_3_2_5 :
    (∀ n : ℕ, LimitIn RealDistance RealDistance (Ico 0 1) (fun x => (x : ℝ)^n) 1 1) ∧
    PointwiseIn RealDistance (fun n (x : ↥(Ico (0 : ℝ) 1)) => (x : ℝ)^n)
      (fun x => endpointValue x) ∧
    LimitIn RealDistance RealDistance (Ico 0 1) (fun x => endpointValue x) 1 0 ∧
    ¬ LimitIn RealDistance RealDistance (Ico 0 1) (fun x => endpointValue x) 1 1 := by
  have hz : LimitIn RealDistance RealDistance (Ico 0 1) (fun x => endpointValue x) 1 0 := by
    refine ⟨example_1_3_2.1,fun ε hε => ⟨1,zero_lt_one,fun t _ => ?_⟩⟩
    simp only [endpointValue,if_neg t.property.2.ne,example_1_1_4.self]
    exact hε
  refine ⟨fun n => ⟨example_1_3_2.1,fun ε hε => ?_⟩,fun x =>
    example_3_2_4.2.2.1 ⟨x.val,x.property.1,x.property.2.le⟩,hz,
    fun h => zero_ne_one (remark_3_1_6 example_1_1_4 example_1_1_4 hz h)⟩
  have hc : ContinuousAt (fun x : ℝ => x ^ n) 1 := (continuous_id.pow n).continuousAt
  obtain ⟨δ,hδ,hb⟩ := continuousAtBridge.mpr hc ε hε
  refine ⟨δ,hδ,fun t ht => ?_⟩
  change dist ((t : ℝ)^n) (1 : ℝ) < ε
  simpa only [one_pow] using hb t.val ht

abbrev PowerLimitOrdersDiffer := example_3_2_5

/-- Approaching one from [0,1) gives the ordinary left neighborhood. -/
private lemma segmentLimitFromLeft {f : ℝ → ℝ} {L : ℝ}
    (limit : LimitIn RealDistance RealDistance (Ico 0 1) (fun x => f x) 1 L) :
    Tendsto f (𝓝[<] 1) (𝓝 L) := by
  rw [← nhdsWithin_Ico_eq_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε positive
  obtain ⟨δ, radius, bound⟩ := limit.2 ε positive
  exact ⟨δ, radius, fun x member near => bound ⟨x, member⟩ near⟩

lemma fixedPowerFromLeft (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n) (𝓝[<] 1) (𝓝 1) :=
  segmentLimitFromLeft (PowerLimitOrdersDiffer.1 n)

theorem p057_l27 :
    Tendsto (fun x : ℝ => limUnder atTop (fun n : ℕ => x ^ n)) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun n : ℕ => limUnder (𝓝[<] 1) (fun x : ℝ => x ^ n)) atTop (𝓝 1) ∧
    (0 : ℝ) ≠ 1 := by
  obtain ⟨_, pointwise, endpointLimit, _⟩ := PowerLimitOrdersDiffer
  have fromLeft : Tendsto endpointValue (𝓝[<] 1) (𝓝 0) :=
    segmentLimitFromLeft endpointLimit
  refine ⟨fromLeft.congr' ?_, ?_, zero_ne_one⟩
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x inside
    have inner : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 (endpointValue x)) :=
      convergenceBridge.mp (pointwise ⟨x, inside.1.le, inside.2⟩)
    exact inner.limUnder_eq.symm
  · have innerOne (n : ℕ) : limUnder (𝓝[<] 1) (fun x : ℝ => x ^ n) = 1 :=
      (fixedPowerFromLeft n).limUnder_eq
    simp only [innerOne]
    exact tendsto_const_nhds

abbrev IteratedPowerLimits := p057_l27

theorem largePowerNearOne (n : ℕ) :
    ∃ x ∈ Ioo (0 : ℝ) 1, 1 / 2 < x ^ n := by
  have h := (fixedPowerFromLeft n).eventually
    (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
  exact (Eventually.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) h).exists

theorem p058_l31 (n : ℕ) :
    (|(0.1 : ℝ)^n| < 0.1 ↔ 2 ≤ n) ∧
    (|(0.5 : ℝ)^n| < 0.1 ↔ 4 ≤ n) ∧
    (|(0.9 : ℝ)^n| < 0.1 ↔ 22 ≤ n) ∧ segmentPower n rightEnd = endpointValue rightEnd := by
  have threshold (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1)
      (h : 0.1 ≤ x^k) (h' : x^(k+1) < 0.1) : |x^n| < 0.1 ↔ k + 1 ≤ n := by
    rw [abs_of_nonneg (pow_nonneg hx n)]
    constructor
    · intro hn
      by_contra! hn'
      exact hn.not_ge (h.trans (pow_le_pow_of_le_one hx hx' (by omega)))
    · intro hn
      exact (pow_le_pow_of_le_one hx hx' hn).trans_lt h'
  refine ⟨threshold _ 1 ?_ ?_ ?_ ?_,threshold _ 3 ?_ ?_ ?_ ?_,
    threshold _ 21 ?_ ?_ ?_ ?_,?_⟩ <;> norm_num [segmentPower,rightEnd,endpointValue]

abbrev ExactPowerThresholds := p058_l31

/-- Each exponent has a witness to a fixed positive error on [0,1]. -/
lemma powerErrorNearOne (n : ℕ) :
    ∃ x : Chapter01.UnitSegment, 1 / 2 < RealDistance (segmentPower n x) (endpointValue x) := by
  obtain ⟨x, inside, large⟩ := largePowerNearOne n
  refine ⟨⟨x, inside.1.le, inside.2.le⟩, ?_⟩
  change 1 / 2 < |x^n - endpointValue x|
  rw [endpointValue, if_neg inside.2.ne, sub_zero]
  exact large.trans_le (le_abs_self _)

theorem p059_l04 : ¬ ∃ f, UniformLimitIn RealDistance segmentPower f := by
  rintro ⟨f, uniform⟩
  have pointwise := example_3_2_4.2.2.1
  rw [remark_3_2_8 example_1_1_4 uniform pointwise] at uniform
  obtain ⟨N, _, bound⟩ := uniform (1 / 2) (by norm_num)
  obtain ⟨x, large⟩ := powerErrorNearOne (N + 1)
  exact large.not_ge (bound (N + 1) (Nat.lt_succ_self N) x).le

abbrev NoUniformLimitForPowers := p059_l04

end

end Tao.Analysis2.Chapter03
