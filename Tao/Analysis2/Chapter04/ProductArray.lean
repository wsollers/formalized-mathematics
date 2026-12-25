import Tao.Analysis2.Chapter04.ProductColumns
import Tao.Analysis2.Chapter04.RecenteringSeries
import Tao.Analysis2.Chapter04.RecenteringBounds

/-! Theorem 4.4.1 (PDF 91). Evaluate the product array by rows. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08

variable {u v : ℕ → ℝ} {U V : ℝ}

theorem p091_l20 (hu : Summable u) (hs : SumsTo u U) (ht : SumsTo v V) :
    SumsTo (fun n => ∑' m, productArray u v (n,m)) (U*V) := by
  have he := remark_7_2_3 hu.hasSum.tendsto_sum_nat hs
  simp only [productArray,tsum_mul_right,he]
  exact proposition_7_2_14_b ht U

abbrev ProductByRows := @p091_l20

end

end Tao.Analysis2.Chapter04
