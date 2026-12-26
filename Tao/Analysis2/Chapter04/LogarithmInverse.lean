import Tao.Analysis2.Chapter04.PositiveExponentialRange
import Tao.Analysis1.Chapter10.Inverse

/-! The logarithm on the positive ray (PDF 93).
Monotonicity, continuity and the inverse function derivative. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

theorem p093_l35 :
    ContinuousOn seriesLog (Ioi 0) ∧ StrictMonoOn seriesLog (Ioi 0) := by
  constructor
  · intro y hy
    obtain ⟨a,ha⟩ := (p093_l27_limits.2.eventually (gt_mem_nhds (show 0 < y from hy))).exists
    obtain ⟨b,hb⟩ := (p093_l27_limits.1.eventually (eventually_gt_atTop y)).exists
    have hab := (theorem_4_5_2_f a b).mp (lt_trans ha hb)
    obtain ⟨_,g,_,hi,hc,_⟩ := exercise_9_8_4 hab theorem_4_5_2_c.1.continuousOn
      (seriesExpStrictMono.strictMonoOn _)
    have he : EqOn seriesLog g (Icc (seriesExp a) (seriesExp b)) := by
      intro z hz
      apply seriesExpStrictMono.injective
      rw [seriesExpLog ((seriesExpPositive a).trans_le hz.1),hi.2 hz]
    exact ((hc.congr he).continuousAt (Icc_mem_nhds ha hb)).continuousWithinAt
  · intro x hx y hy h
    apply (theorem_4_5_2_f _ _).mp
    rwa [seriesExpLog hx,seriesExpLog hy]

abbrev LogarithmContinuousIncreasing := p093_l35

theorem theorem_4_5_6_a_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt seriesLog (1/y) y := by
  have hd : HasSlope univ seriesExp (seriesLog y) y := by
    refine definition_10_1_1_iff.mpr ⟨mem_univ _,punctureAdheres _,?_⟩
    have h := theorem_4_5_2_b (seriesLog y)
    rw [seriesExpLog hy] at h
    exact h.hasDerivWithinAt
  have h := theorem_10_4_2 p093_l28.mapsTo (fun _ _ => mem_univ _)
    definition_4_5_5_inverse (seriesExpLog hy) hd (p093_l35.1 _ hy) hy.ne'
  exact (definition_10_1_1_iff.mp h).2.2.hasDerivAt (Ioi_mem_nhds hy)

abbrev LogarithmDerivative := @theorem_4_5_6_a_derivative

theorem seriesLogBridge {y : ℝ} (hy : 0 < y) : seriesLog y = Real.log y := by
  apply seriesExpStrictMono.injective
  rw [seriesExpLog hy,seriesExpBridge,Real.exp_log hy]

end

end Tao.Analysis2.Chapter04
