import Tao.Analysis2.Chapter03.ShrinkingPulse
import Tao.Analysis2.Chapter03.TranslatingPulse
import Tao.Analysis1.Chapter11.Fundamental
import Tao.Analysis1.Chapter11.Monotone
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-! Example 3.2.6. The continuous variant (PDF 57).
All integrals here use Analysis I's Riemann sums. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Filter Set Topology Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped Classical

theorem zeroIntegral {a b : ℝ} (h : a ≤ b) : RI (Icc a b) (fun _ => 0) 0 := by
  simpa only [zero_mul] using RIcc h 0

def smoothPulse (n : ℕ) (x : ℝ) := 2 * (((n : ℝ) + 1) * x^n) * (1 - x^(n+1))

theorem smoothPulseContinuous (n : ℕ) : Continuous (smoothPulse n) :=
  (continuous_const.mul (continuous_const.mul (continuous_id.pow n))).mul
    (continuous_const.sub (continuous_id.pow (n+1)))

theorem smoothPulseIntegral (n : ℕ) : RI UnitSegment (smoothPulse n) 1 := by
  let F (x : ℝ) := x^(n+1) * (2 - x^(n+1))
  have d : Antiderivative UnitSegment (smoothPulse n) F := by
    intro x hx
    refine definition_10_1_1_iff.mpr ⟨hx,closedCluster zero_lt_one hx,?_⟩
    have h := hasDerivAt_pow (n+1) x
    apply HasDerivAt.hasDerivWithinAt
    apply (h.mul (h.const_sub 2)).congr_deriv
    simp [smoothPulse]
    ring
  obtain ⟨t,ht⟩ := corollary_11_5_2 ((smoothPulseContinuous n).continuousOn (s := UnitSegment))
  have he := theorem_11_9_4 zero_lt_one ht d
  norm_num [F] at he
  rwa [← he]

theorem p057_l60 :
    (∀ n, Continuous (smoothPulse n) ∧ RI UnitSegment (smoothPulse n) 1) ∧
    PointwiseIn RealDistance (fun n (x : UnitSegment) => smoothPulse n x) (fun _ => 0) ∧
    RI UnitSegment (fun _ => 0) 0 := by
  refine ⟨fun n => ⟨smoothPulseContinuous n,smoothPulseIntegral n⟩,
    fun x => convergenceBridge.mpr ?_,zeroIntegral zero_le_one⟩
  rcases x.property.2.eq_or_lt with hx|hx
  · simp [smoothPulse,hx]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 hx
  have h' := tendsto_self_mul_const_pow_of_lt_one x.property.1 hx
  have hc := ((h'.add h).const_mul 2).mul ((h.mul_const (x : ℝ)).const_sub 1)
  rw [zero_add,mul_zero,zero_mul] at hc
  exact hc.congr fun n => by simp only [smoothPulse,pow_succ,add_mul,one_mul]

abbrev ContinuousPulseLosesArea := p057_l60

end

end Tao.Analysis2.Chapter03
