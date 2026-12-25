import Tao.Analysis2.Chapter04.RecenteringSeries
import Tao.Analysis2.Chapter04.RecenteringBounds

/-! First half of Theorem 4.4.1 (PDF 90–91). For two absolutely
convergent series bound the partial sums of absolute rows by DC,
evaluate the rows and then interchange their order by Fubini. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08

variable {u v : ℕ → ℝ} {U V : ℝ}

def productArray (u v : ℕ → ℝ) (p : ℕ × ℕ) := u p.2 * v p.1

theorem p090_l51 (hv : Summable v) (u : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑' m, |productArray u v (n,m)|) ≤
      (∑' n, |v n|) * (∑' m, |u m|) := by
  simp only [productArray,abs_mul,tsum_mul_right,← Finset.mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hv.abs.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _))
    (tsum_nonneg fun _ => abs_nonneg _)

abbrev ProductAbsoluteRowBound := @p090_l51

theorem p090_l52 (hu : Summable u) (hv : Summable v) :
    Summable (productArray u v) := by
  rw [← summable_abs_iff]
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun n => ?_,?_⟩
  · exact (hu.mul_right (v n)).abs
  · exact summable_of_sum_range_le (fun n => tsum_nonneg fun m => abs_nonneg _)
      (p090_l51 hv u)

abbrev AbsoluteProductArray := @p090_l52

theorem p091_l20 (hu : Summable u) (hs : SumsTo u U) (ht : SumsTo v V) :
    SumsTo (fun n => ∑' m, productArray u v (n,m)) (U*V) := by
  have he := remark_7_2_3 hu.hasSum.tendsto_sum_nat hs
  simp only [productArray,tsum_mul_right,he]
  exact proposition_7_2_14_b ht U

abbrev ProductByRows := @p091_l20

theorem p091_l38 (hu : Summable u) (hv : Summable v) (hs : SumsTo u U) (ht : SumsTo v V) :
    SumsTo (fun m => ∑' n, productArray u v (n,m)) (U*V) := by
  obtain ⟨_,_,_,_,h₁,_,h₂⟩ :=
    theorem_8_2_2 ((ListedSummability corollary_8_1_13).mpr (p090_l52 hu hv))
  rwa [remark_7_2_3 h₁ (p091_l20 hu hs ht)] at h₂

abbrev ProductByColumns := @p091_l38

end

end Tao.Analysis2.Chapter04
