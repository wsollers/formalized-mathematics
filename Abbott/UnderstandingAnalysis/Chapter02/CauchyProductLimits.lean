import Abbott.UnderstandingAnalysis.Chapter02.MertensProduct
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.RingTheory.PowerSeries.Basic

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem CauchyProductPowerSeries (a b : ℕ+ → ℝ) (A B : ℝ)
    (hA : OrderedSeriesSum a A) (hB : OrderedSeriesSum b B) (x : ℝ) (hx : |x|<1) :
    (∑' n : ℕ,a n.succPNat*x^n)*(∑' n : ℕ,b n.succPNat*x^n)=
      ∑' n : ℕ,CauchyProduct a b n*x^n := by
  have ha := summable_powerSeries_of_norm_lt_one (OrderedSumNatBridge a A hA).cauchySeq
    (show ‖x‖<1 from hx)
  have hb := summable_powerSeries_of_norm_lt_one (OrderedSumNatBridge b B hB).cauchySeq
    (show ‖x‖<1 from hx)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.norm hb.norm]
  apply tsum_congr
  intro n
  change (∑ p ∈ Finset.antidiagonal n,(a p.1.succPNat*x^p.1)*(b p.2.succPNat*x^p.2))=
    (∑ p ∈ Finset.antidiagonal n,a p.1.succPNat*b p.2.succPNat)*x^n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he : p.1+p.2=n := Finset.mem_antidiagonal.mp hp
  calc
    _ = (a p.1.succPNat*b p.2.succPNat)*(x^p.1*x^p.2) := by ring
    _ = _ := by rw [← pow_add,he]

theorem theorem_P096L020 (a b : ℕ+ → ℝ) (A B C : ℝ)
    (hA : OrderedSeriesSum a A) (hB : OrderedSeriesSum b B)
    (hC : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,CauchyProduct a b k) atTop (𝓝 C)) : C=A*B := by
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (OrderedSumNatBridge a A hA)
  have hb := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (OrderedSumNatBridge b B hB)
  have hc := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hC
  have he : (fun x : ℝ => (∑' n : ℕ,a n.succPNat*x^n)*(∑' n : ℕ,b n.succPNat*x^n)) =ᶠ[𝓝[<] 1]
      (fun x => ∑' n : ℕ,CauchyProduct a b n*x^n) := by
    have hpos : ∀ᶠ x : ℝ in 𝓝[<] 1,0<x :=
      (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos,self_mem_nhdsWithin] with x hx0 hx1
    exact CauchyProductPowerSeries a b A B hA hB x (by rw [abs_of_pos hx0]; exact hx1)
  exact (tendsto_nhds_unique ((ha.mul hb).congr' he) hc).symm
abbrev ConvergentCauchyProductHasTheProductOfLimits := theorem_P096L020

theorem theorem_P096L039 (a b : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (a*b)=
      ∑ k ∈ Finset.range (n+1),PowerSeries.coeff k a*PowerSeries.coeff (n-k) b := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i a*PowerSeries.coeff j b) n
abbrev FormalPowerSeriesMultiplicationUsesConvolution := theorem_P096L039

end Abbott.UnderstandingAnalysis.Chapter02
