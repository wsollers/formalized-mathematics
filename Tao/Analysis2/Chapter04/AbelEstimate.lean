import Tao.Analysis2.Chapter04.SummationByParts
import Tao.Analysis2.Chapter04.AbelRemainders
import Tao.Analysis2.Chapter04.UniformPowerSeries
import Tao.Analysis1.Chapter08.Families

/-! Abel's theorem (PDF 87–89). Normalize at one and bound the remainder by
the series of absolute values. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

variable {d : ℕ → ℝ} {D y ε : ℝ}

def weightedError (d : ℕ → ℝ) (D y : ℝ) (n : ℕ) :=
  |remainder d D (n+1)| * weight y n

def errorTotal (d : ℕ → ℝ) (D y : ℝ) := ∑' n, weightedError d D y n

theorem p088_l32 (hd : SumsTo d D) (hy : y ∈ Ico (0:ℝ) 1) :
    SumsTo (weightedError d D y) (errorTotal d D y) ∧
      |PowerSeriesSum 0 d y - D| ≤ errorTotal d D y := by
  have ha : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  obtain ⟨M,_,hb⟩ := ConvergentMajorant _ ⟨0,(p087_l81 hd).2.1⟩
  have ht := proposition_7_2_14_b (p088_l78 ha 0) M
  have hm (n) : |weightedError d D y n| ≤ M * weight y (0+n) := by
    rw [weightedError,zero_add,abs_of_nonneg (mul_nonneg (abs_nonneg _) (weightNonneg hy _))]
    exact mul_le_mul_of_nonneg_right (hb _) (weightNonneg hy _)
  have hsum : Summable (weightedError d D y) :=
    (corollary_7_3_2 hm ⟨_,ht⟩).choose_spec.choose |> fun h =>
      (Tao.Analysis1.Chapter08.AbsoluteSummabilityBridge _).mp h
  have hE : SumsTo (weightedError d D y) (errorTotal d D y) := hsum.hasSum.tendsto_sum_nat
  refine ⟨hE,?_⟩
  have he : weightedError d D y =
      fun n => |remainder d D (n+1) * (y^(n+1)-y^n)| := by
    funext n
    rw [weightedError,abs_mul,abs_sub_comm (y^(n+1)),abs_of_nonneg (show 0 ≤ y^n-y^(n+1) from weightNonneg hy n),weight]
  rw [he] at hE
  obtain ⟨L,hL,hl⟩ := exercise_7_2_4 hE
  rw [remark_7_2_3 hL (p088_l12 hd ha),abs_sub_comm] at hl
  exact hl

abbrev AbsoluteAbelEstimate := @p088_l32

end

end Tao.Analysis2.Chapter04
