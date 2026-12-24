import Tao.Analysis2.Chapter03.PolynomialKernels
import Tao.Analysis2.Chapter03.PolynomialApproximationIdentity

/-! Kernel normalization for the earlier Riemann integral relation used by
the convolution estimates. Lemma 3.8.8 is in PolynomialApproximationIdentity. -/

namespace Tao.Analysis2.Chapter03

open Set

theorem kernelForConvolution {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ f, ApproximateIdentity ε δ f ∧ PolynomialOn (Icc (-1) 1) f := by
  obtain ⟨n, hn, small⟩ := chooseKernelExponent hε hδ hδ'
  obtain ⟨A,hA,hB⟩ := kernelAreaForNormalization n hn
  have hA' : 0 < A := lt_of_lt_of_le (by positivity) hB
  obtain ⟨f, hsup, hplus, hf, he, tail, hp⟩ := scaledKernelProperties hn hδ small hB
  refine ⟨f,⟨hε,hδ,hδ',hsup,hplus,hf,(compactIntegralOn hf hsup).mpr ?_,tail⟩,hp⟩
  have h := hA.scale (1/A)
  rw [show 1/A*A = 1 by field_simp] at h
  exact h.congr he.symm

end Tao.Analysis2.Chapter03
