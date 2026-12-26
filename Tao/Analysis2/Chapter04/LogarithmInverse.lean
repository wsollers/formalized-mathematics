import Tao.Analysis2.Chapter04.PositiveExponentialRange
import Tao.Analysis1.Chapter10.Inverse

/-! The derivative of the logarithm on the positive ray (PDF 93). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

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
