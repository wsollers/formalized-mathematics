import Tao.Analysis2.Chapter03.CompactSupport
import Tao.Analysis2.Chapter03.KernelArea
import Tao.Analysis1.Chapter11.Fundamental
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Indicator

/-! The earlier integral representation used for normalization in the convolution
argument. The Darboux proof of Exercise 3.8.2(b) is in KernelArea (PDF 77). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Filter Topology Polynomial Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped Classical

variable {a b ε δ : ℝ} {f : ℝ → ℝ}

theorem quadraticLowerArea (n : ℕ) (hn : 0 < n) :
    let u := 1 / Real.sqrt n
    RI (Icc (-u) u) (fun x => 1 - n*x^2) (4*u/3) := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  have hi : -u < u := by linarith
  have hd : Antiderivative (Icc (-u) u) (fun x => 1 - n*x^2) (quadraticPrimitive n) := by
    intro x hx
    exact definition_10_1_1_iff.mpr
      ⟨hx,closedCluster hi hx,(quadraticPrimitiveSlope n x).hasDerivWithinAt⟩
  obtain ⟨A,hA⟩ := corollary_11_5_2 (a := -u) (b := u) (f := fun x => 1 - n*x^2) (by fun_prop)
  have h := theorem_11_9_4 hi hA hd
  rwa [← quadraticPrimitiveIncrement n hn, ← h]

theorem kernelAreaForNormalization (n : ℕ) (hn : 0 < n) :
    ∃ A, RI (Icc (-1) 1) (kernelPower n) A ∧ 1 / Real.sqrt n ≤ A := by
  let u := 1 / Real.sqrt n
  have hu : 0 < u := by unfold u; positivity
  have ht : u ≤ 1 := by
    have h₀ : (1:ℝ) ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    simpa [u] using one_div_le_one_div_of_le zero_lt_one h₀
  have hsub := Icc_subset_Icc (neg_le_neg ht) ht
  have hc : Continuous (kernelPower n) := by unfold kernelPower; fun_prop
  obtain ⟨A,hA⟩ := corollary_11_5_2 (hc.continuousOn (s := Icc (-1) 1))
  have h' := hA.restrict boxCC hsub
  have hl := (quadraticLowerArea n hn).mono h' (by
    intro x hx
    have h := hsub hx
    exact exercise_3_8_2_a (x^2) (sq_nonneg _) (by nlinarith [h.1,h.2]) n)
  refine ⟨A,hA,le_trans ?_ (hl.trans (RI.subinterval hA h' hsub (kernelNonneg n)))⟩
  change u ≤ 4*u/3
  linarith

end

end Tao.Analysis2.Chapter03
