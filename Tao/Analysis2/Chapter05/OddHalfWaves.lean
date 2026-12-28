import Tao.Analysis2.Chapter05.PlancherelTheorem
import Tao.Analysis1.Chapter07.Condensation

/-! Remark 5.5.2 (PDF 121). Supplied proof of the continuous
counterexample. On the unit interval take a sine with an odd number
of half-waves. Its periodic extension is continuous. Pairing it
with each character gives two reciprocal odd frequencies. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter04 Tao.Analysis1.Chapter11
open scoped ComplexConjugate

def halfFrequency (k : ℤ) := (2*(k:ℝ)+1)*firstSineZero

def halfWave (k : ℤ) (t : ℝ) := Real.sin (halfFrequency k*t)

def oddWave (N : ℕ) : ℝ → ℂ := periodize (fun t => (halfWave N t:ℂ))

theorem halfFrequencyPositive {k : ℤ} (hk : 0 ≤ k) : 0 < halfFrequency k := by
  exact mul_pos (by positivity) p104_l06.1

theorem halfFrequencyEnd (k : ℤ) :
    Real.sin (halfFrequency k) = 0 ∧ Real.cos (halfFrequency k) = -1 := by
  have hs := remark_5_1_3 example_5_1_2.1 k firstSineZero
  have hc := remark_5_1_3 example_5_1_2.2.1 k firstSineZero
  rw [show halfFrequency k = firstSineZero + k*(2*firstSineZero) by unfold halfFrequency; ring]
  exact ⟨(Complex.ofReal_injective hs).trans p104_l06.2,
    (Complex.ofReal_injective hc).trans p104_l10⟩

theorem oddWaveEnds (N : ℕ) : (halfWave N 0:ℂ) = (halfWave N 1:ℂ) := by
  rw [halfWave,halfWave,mul_zero,mul_one,theorem_4_7_2_e.1,(halfFrequencyEnd _).1]

theorem oddWavePeriodic (N : ℕ) : ContinuousPeriodic (oddWave N) := by
  apply periodizeContinuous (oddWaveEnds N)
  unfold halfWave
  fun_prop

theorem oddWaveBound (N : ℕ) (x : ℝ) : ‖oddWave N x‖ ≤ 1 := by
  rw [oddWave,periodize,Complex.norm_real,Real.norm_eq_abs,halfWave]
  exact abs_le.mpr (theorem_4_7_2_a _).2.1

theorem halfWaveIntegral {k : ℤ} (hk : 0 ≤ k) :
    RI (Icc (0:ℝ) 1) (halfWave k) (2 / halfFrequency k) := by
  let F (t : ℝ) := -Real.cos (halfFrequency k*t)/halfFrequency k
  have h := halfFrequencyPositive hk
  have hd (t : ℝ) : HasDerivAt F (halfWave k t) t := by
    have he := (hasDerivAt_id' t).const_mul (halfFrequency k)
    have ht := (((theorem_4_7_2_b (halfFrequency k*t)).2.comp t he).neg).div_const (halfFrequency k)
    simpa only [mul_one,neg_mul,neg_neg,mul_div_cancel_right₀ _ h.ne'] using! ht
  have hc : Continuous (halfWave k) := by unfold halfWave; fun_prop
  have hi := primitiveIntegral (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn (fun t _ => hd t)
  have he : F 1 - F 0 = 2 / halfFrequency k := by
    unfold F
    rw [mul_one,mul_zero,(halfFrequencyEnd _).2,theorem_4_7_2_e.2]
    ring
  rwa [he] at hi

theorem halfWaveProduct (N : ℕ) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (oddWave N x * conj (character n x)).re =
      (1/2)*(halfWave (N+n) x + halfWave (N-n) x) := by
  have he : oddWave N x = (halfWave N x:ℂ) :=
    periodizeOnClosed (f := fun t => (halfWave N t:ℂ)) (oddWaveEnds N) hx
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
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

theorem oddWaveCoefficient (N : ℕ) (n : ℤ) (hn : n ∈ frequencyBand N) :
    (FourierTransform (oddWave N) n).re =
      1 / halfFrequency (N+n) + 1 / halfFrequency (N-n) := by
  rw [inFrequencyBand] at hn
  have hl := halfWaveIntegral (k := N+n) (by omega)
  have hr := halfWaveIntegral (k := N-n) (by omega)
  have hi := ((hl.add hr).scale (1/2))
  have he : RI (Icc 0 1) (fun t => (oddWave N t * conj (character n t)).re)
      ((1/2)*(2/halfFrequency (N+n) + 2/halfFrequency (N-n))) :=
    hi.congr (fun t ht => (halfWaveProduct N n ht).symm)
  exact ((extendedInnerProductArea (oddWavePeriodic N) (p113_l29 n)).1.unique he).trans (by ring)

end

end Tao.Analysis2.Chapter05
