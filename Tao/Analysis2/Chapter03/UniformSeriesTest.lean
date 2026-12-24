import Tao.Analysis2.Chapter03.CauchySeriesSums
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A degree-by-degree root bound for the geometric example (PDF 66). -/

namespace Tao.Analysis2.Chapter03

open Chapter01

/-- The uniform-bound case of the root test. The first term has label one,
so each root has positive degree. -/
theorem seriesOfRootBound {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hroot : ∀ i, |a i| ^ (((i + 1 : ℕ) : ℝ)⁻¹) ≤ r) :
    AbsolutelyConvergentNumericalSeries a ∧ NumericalSeriesConverges a := by
  have hterm (i : ℕ) : |a i| ≤ r^(i+1) := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg (a i)) _) (hroot i) (i+1)
    rwa [Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.succ_ne_zero i)] at hp
  let x : openSegment := ⟨r, by linarith, hr'⟩
  have hgeo : CauchySeq (fun n => ∑ i ∈ Finset.range n, r^(i+1)) :=
    ((remark_3_5_3.mp example_3_5_4.1) x).cauchySeq
  have compare (b : ℕ → ℝ) (hb : ∀ i, |b i| ≤ r^(i+1)) : NumericalSeriesConverges b := by
    have hsum := cauchySeq_range_of_norm_bounded (f := b) (g := fun i => r^(i+1)) hgeo
      (fun i => by simpa only [Real.norm_eq_abs] using hb i)
    obtain ⟨L, hL⟩ := example_1_4_11.1 _ (cauchyBridge.mpr hsum)
    exact ⟨L, convergenceBridge.mp hL⟩
  exact ⟨compare (fun i => |a i|) (fun i => by simpa only [abs_abs] using hterm i),
    compare a hterm⟩

end Tao.Analysis2.Chapter03
