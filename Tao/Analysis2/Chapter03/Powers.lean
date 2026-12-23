import Tao.Analysis2.Chapter03.Pointwise
import Tao.Analysis2.Chapter03.LimitTests
import Tao.Analysis1.Chapter01.IteratedLimits

/-! §3.2. Powers on the closed unit segment and limits from the left (PDF 57–59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology

def endpointValue (x : ℝ) : ℝ := if x = 1 then 1 else 0

def segmentPower (n : ℕ) (x : Chapter01.UnitSegment) := (x : ℝ) ^ n

theorem endpointJump : ¬ ContinuousOn endpointValue Chapter01.UnitSegment := by
  intro h
  have hc := (continuousOn_iff_continuous_restrict.mp h).continuousAt (x := rightEnd)
  obtain ⟨δ,hδ,hb⟩ := continuousAtBridge.mpr hc 1 zero_lt_one
  obtain ⟨x,hx,hx'⟩ := example_1_3_2.1 δ hδ
  have hh := hb ⟨x,hx'.1,hx'.2.le⟩ hx
  norm_num [Set.restrict,Real.dist_eq,rightEnd,endpointValue,hx'.2.ne] at hh

theorem example_3_2_4 :
    (∀ n, ContinuousIn dist RealDistance (segmentPower n)) ∧
    (∀ n : ℕ, DifferentiableOn ℝ (fun x : ℝ => x ^ n) Chapter01.UnitSegment) ∧
    PointwiseIn RealDistance segmentPower (fun x => endpointValue x) ∧
    ¬ ContinuousOn endpointValue Chapter01.UnitSegment ∧ ¬ DifferentiableOn ℝ endpointValue Chapter01.UnitSegment := by
  refine ⟨fun n => continuousBridge.mpr (continuous_subtype_val.pow n),
    fun n => (differentiable_id.pow n).differentiableOn, fun x => convergenceBridge.mpr ?_,
    endpointJump,fun h => endpointJump h.continuousOn⟩
  rcases x.property.2.eq_or_lt with h|h
  · simp [segmentPower,h,endpointValue]
  · simp only [endpointValue,if_neg h.ne]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 h

abbrev PowersHaveDiscontinuousLimit := example_3_2_4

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

abbrev p057_l27 := Tao.Analysis1.Chapter01.example_1_2_8
abbrev IteratedPowerLimits := p057_l27

theorem largePowerNearOne (n : ℕ) :
    ∃ x ∈ Ioo (0 : ℝ) 1, 1 / 2 < x ^ n := by
  have h := (Tao.Analysis1.Chapter01.example_1_2_8_inner.2 n).eventually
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

theorem p059_l04 : ¬ ∃ f, UniformLimitIn RealDistance segmentPower f := by
  rintro ⟨f,h⟩
  rw [remark_3_2_8 example_1_1_4 h example_3_2_4.2.2.1] at h
  obtain ⟨N,_,ht⟩ := h (1/2) (by norm_num)
  obtain ⟨x,hx,hp⟩ := largePowerNearOne (N+1)
  have hb := ht (N+1) (by omega) ⟨x,hx.1.le,hx.2.le⟩
  change |x^(N+1) - endpointValue x| < 1/2 at hb
  rw [endpointValue,if_neg hx.2.ne,sub_zero] at hb
  exact hp.not_ge ((le_abs_self _).trans hb.le)

abbrev NoUniformLimitForPowers := p059_l04

end

end Tao.Analysis2.Chapter03
