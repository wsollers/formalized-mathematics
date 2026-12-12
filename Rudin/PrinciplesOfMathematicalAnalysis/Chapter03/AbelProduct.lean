import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Mertens
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem helper_power_cauchy_identity (a b : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    definition_3_48 (fun k => a k*z^k) (fun k => b k*z^k) n =
      definition_3_48 a b n*z^n := by
  unfold definition_3_48
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have he : z^k*z^(n-k)=z^n := by rw [← pow_add,Nat.add_sub_of_le hk']
  calc
    _ = (a k*b (n-k))*(z^k*z^(n-k)) := by ring
    _ = _ := by rw [he]
abbrev PowerWeightedCauchyProductIdentity := @helper_power_cauchy_identity

theorem theorem_3_51 (a b : ℕ → ℂ) (A B C : ℂ)
    (ha : definition_3_21 a A) (hb : definition_3_21 b B)
    (hc : definition_3_21 (definition_3_48 a b) C) : C=A*B := by
  have hta := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ((helper_series_limit_iff _ _).mp ha)
  have htb := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ((helper_series_limit_iff _ _).mp hb)
  have htc := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ((helper_series_limit_iff _ _).mp hc)
  have htA := tendsto_map'_iff.mp hta
  have htB := tendsto_map'_iff.mp htb
  have htC := tendsto_map'_iff.mp htc
  have he : (fun r : ℝ => ∑' n, definition_3_48 a b n*(r:ℂ)^n) =ᶠ[𝓝[<] (1:ℝ)]
      (fun r : ℝ => (∑' n, a n*(r:ℂ)^n)*(∑' n, b n*(r:ℂ)^n)) := by
    filter_upwards [self_mem_nhdsWithin,
      (lt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr0
    have hz : ‖(r:ℂ)‖<1 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using (show r<1 from hr)
    have hsa := summable_powerSeries_of_norm_lt_one ((helper_series_limit_iff _ _).mp ha).cauchySeq hz
    have hsb := summable_powerSeries_of_norm_lt_one ((helper_series_limit_iff _ _).mp hb).cauchySeq hz
    have hid := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsa.norm hsb.norm
    have hid' := hid.symm
    change (∑' n, definition_3_48 (fun k => a k*(r:ℂ)^k) (fun k => b k*(r:ℂ)^k) n) = _ at hid'
    simpa only [helper_power_cauchy_identity] using hid'
  exact tendsto_nhds_unique htC ((htA.mul htB).congr' he.symm)
abbrev AbelTheoremForConvergentCauchyProducts := @theorem_3_51

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
