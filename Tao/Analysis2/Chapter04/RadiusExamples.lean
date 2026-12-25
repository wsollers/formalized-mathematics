import Tao.Analysis2.Chapter04.FormalPowerSeries
import Tao.Analysis2.Chapter04.QuadraticCoefficientRadius
import Tao.Analysis1.Chapter07.Boundary

/-! Realizing the values in Remark 4.1.4 (PDF 80). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

theorem rootsOfPowers {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    LabelledRoots 0 (fun n => q^n) i = q := by
  rw [positiveLabelRoot,abs_of_nonneg (pow_nonneg hq _),
    Real.pow_rpow_inv_natCast hq (by omega : i+1 ≠ 0)]

theorem remark_4_1_4_range (r : ℝ≥0∞) :
    ∃ c, (UpperLimit (LabelledRoots 0 c)).toENNReal = r ∧ Radius c = r⁻¹ := by
  suffices h : ∃ c, (UpperLimit (LabelledRoots 0 c)).toENNReal = r by
    obtain ⟨c,hc⟩ := h
    exact ⟨c,hc,congrArg (·⁻¹) hc⟩
  by_cases hr : r = ∞
  · refine ⟨fun n => (2:ℝ)^(n^2),?_⟩
    rw [hr]
    exact (congrArg EReal.toENNReal example_4_1_5_b.1).trans EReal.toENNReal_top
  · refine ⟨fun n => r.toReal^n,?_⟩
    have h : Approaches (LabelledRoots 0 (fun n => r.toReal^n)) r.toReal :=
      tendsto_const_nhds.congr (fun i => (rootsOfPowers ENNReal.toReal_nonneg i).symm)
    rw [((EqualEnvelopes ..).mp h).1,EReal.real_coe_toENNReal,ENNReal.ofReal_toReal hr]

abbrev EveryRootGrowthAndRadius := remark_4_1_4_range

end

end Tao.Analysis2.Chapter04
