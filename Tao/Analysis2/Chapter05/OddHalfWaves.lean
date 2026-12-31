import Tao.Analysis2.Chapter05.ContinuousPlancherel
import Tao.Analysis2.Chapter05.TentProfiles
import Tao.Analysis2.Chapter04.HarmonicEndpoints

/-! Remark 5.5.2 (PDF 121). Supplied proof of the continuous
counterexample. On the unit interval take a sine with an odd number
of half-waves. Its periodic extension is continuous. Pairing it
with each character gives two reciprocal odd frequencies. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter03 Chapter04
open scoped ComplexConjugate

def halfFrequency (k : ℤ) := (2*(k:ℝ)+1)*firstSineZero

def halfWave (k : ℤ) (t : ℝ) := Real.sin (halfFrequency k*t)

def oddWave (N : ℕ) : ℝ → ℂ := periodize (fun t => (halfWave N t:ℂ))

theorem halfFrequencyPositive {k : ℤ} (nonnegative : 0 ≤ k) : 0 < halfFrequency k := by
  exact mul_pos (by positivity) p104_l06.1

theorem halfFrequencyEnd (k : ℤ) :
    Real.sin (halfFrequency k) = 0 ∧ Real.cos (halfFrequency k) = -1 := by
  have sine := remark_5_1_3 example_5_1_2.1 k firstSineZero
  have cosine := remark_5_1_3 example_5_1_2.2.1 k firstSineZero
  rw [show halfFrequency k = firstSineZero + k*(2*firstSineZero) by unfold halfFrequency; ring]
  exact ⟨(Complex.ofReal_injective sine).trans p104_l06.2,
    (Complex.ofReal_injective cosine).trans p104_l10⟩

theorem oddWaveEnds (N : ℕ) : (halfWave N 0:ℂ) = (halfWave N 1:ℂ) := by
  rw [halfWave,halfWave,mul_zero,mul_one,theorem_4_7_2_e.1,(halfFrequencyEnd _).1]

theorem oddWavePeriodic (N : ℕ) : ContinuousPeriodic (oddWave N) := by
  apply periodizeContinuous (oddWaveEnds N)
  unfold halfWave
  fun_prop

theorem oddWaveBound (N : ℕ) (x : ℝ) : ‖oddWave N x‖ ≤ 1 := by
  rw [oddWave,periodize,Complex.norm_real,Real.norm_eq_abs,halfWave]
  exact abs_le.mpr (theorem_4_7_2_a _).2.1

theorem halfWaveIntegral {k : ℤ} (nonnegative : 0 ≤ k) :
    RiemannArea (halfWave k) 0 1 (2 / halfFrequency k) := by
  let F (t : ℝ) := -Real.cos (halfFrequency k*t)/halfFrequency k
  have positive := halfFrequencyPositive nonnegative
  have derivative (t : ℝ) : HasDerivAt F (halfWave k t) t := by
    have inner := (hasDerivAt_id' t).const_mul (halfFrequency k)
    have chain := (((theorem_4_7_2_b (halfFrequency k*t)).2.comp t inner).neg).div_const (halfFrequency k)
    simpa only [mul_one,neg_mul,neg_neg,mul_div_cancel_right₀ _ positive.ne'] using! chain
  have continuous : Continuous (halfWave k) := by unfold halfWave; fun_prop
  have area := RiemannArea.ofDerivativeWithin (F := F) zero_lt_one continuous.continuousOn
    (fun t _ => (derivative t).hasDerivWithinAt)
  have endpoint : F 1 - F 0 = 2 / halfFrequency k := by
    unfold F
    rw [mul_one,mul_zero,(halfFrequencyEnd _).2,theorem_4_7_2_e.2]
    ring
  rwa [endpoint] at area

theorem halfWaveProduct (N : ℕ) (n : ℤ) {x : ℝ} (inside : x ∈ Icc 0 1) :
    (oddWave N x * conj (character n x)).re =
      (1/2)*(halfWave (N+n) x + halfWave (N-n) x) := by
  have same : oddWave N x = (halfWave N x:ℂ) :=
    periodizeOnClosed (f := fun t => (halfWave N t:ℂ)) (oddWaveEnds N) inside
  rw [same,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re,show (character n x).re = Real.cos (angle n x) from
      (theorem_4_7_2_f_parts _).1.symm]
  unfold halfWave
  rw [show halfFrequency (N+n)*x = halfFrequency N*x + angle n x by
      unfold halfFrequency angle; push_cast; ring,
    show halfFrequency (N-n)*x = halfFrequency N*x + -(angle n x) by
      unfold halfFrequency angle; push_cast; ring,
    (theorem_4_7_2_d _ _).2,(theorem_4_7_2_d _ _).2,
    (theorem_4_7_2_c _).1,(theorem_4_7_2_c _).2]
  ring

def continuousOddWave (N : ℕ) : ContinuousPeriodicFunction := ⟨oddWave N, oddWavePeriodic N⟩

/-- Product-to-sum reduces the real part to two sine integrals.
The Darboux area of the real component determines its value uniquely. -/
theorem oddWaveCoefficient (N : ℕ) (n : ℤ) (inside : n ∈ frequencyBand N) :
    (ContinuousFourierTransform (continuousOddWave N) n).re =
      1 / halfFrequency (N+n) + 1 / halfFrequency (N-n) := by
  rw [inFrequencyBand] at inside
  have left := halfWaveIntegral (k := N+n) (by omega)
  have right := halfWaveIntegral (k := N-n) (by omega)
  have combined := ((left.add right).scale (1/2))
  have integral : RiemannArea (fun t => (oddWave N t * conj (character n t)).re) 0 1
      ((1/2)*(2/halfFrequency (N+n) + 2/halfFrequency (N-n))) :=
    combined.congr (fun t ht => (halfWaveProduct N n ht).symm)
  have realArea := (remark_5_2_4 (oddWavePeriodic N) (p113_l29 n)).1
  simp only [ClosedIntervalArea, if_pos zero_le_one] at realArea
  exact (realArea.lower.unique integral.lower).trans (by ring)

end

end Tao.Analysis2.Chapter05
