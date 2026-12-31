import Tao.Analysis2.Chapter05.MeanSquareIncomplete
import Tao.Analysis2.Chapter05.FourierProjection

/-! PDF 115, extension to the square wave. Apply the Darboux
area construction from Exercise 5.2.5 to the real and imaginary
parts of the product on the two half-periods. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Complex Chapter03
open scoped ComplexConjugate

variable {f : ℝ → ℂ}

def waveInner (f : ℝ → ℂ) : ℂ :=
  complexDarbouxIntegral 0 1 (fun t => squareWave t * conj (f t))

def waveCoefficient (n : ℤ) : ℂ := waveInner (character n)

def waveRootMeanSquare := Real.sqrt (waveInner squareWave).re

theorem squareWaveMask {u v : ℝ → ℝ} {b : ℝ} (first : RiemannArea u 0 (1/2) b)
    (left : EqOn v u (Ico 0 (1/2))) (right : EqOn v (fun _ => 0) (Ico (1/2) 1)) :
    RiemannArea v 0 1 b := by
  have last := RiemannArea.zero (by norm_num : (1/2 : ℝ) ≤ 1)
  simpa using halfPeriodArea first last left right

theorem squareWaveMaskInner (hf : Continuous f) :
    ComplexArea 0 1 (fun t => squareWave t * conj (f t))
      (∫ t in (0:ℝ)..(1/2), conj (f t)) := by
  obtain ⟨high, low⟩ := example_5_1_4_square.2 0
  rw [Int.cast_zero, zero_add] at high
  rw [Int.cast_zero, zero_add, zero_add] at low
  have ordered : (0 : ℝ) ≤ 1/2 := by norm_num
  have area := continuousComplexArea ordered (show Continuous (fun t => conj (f t)) from hf.star)
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos ordered,
    if_pos zero_le_one] at area ⊢
  refine ⟨squareWaveMask area.1 ?_ ?_, squareWaveMask area.2 ?_ ?_⟩
  · intro t ht
    simp [high t ht]
  · intro t ht
    simp [low t ht]
  · intro t ht
    simp [high t ht]
  · intro t ht
    simp [low t ht]

theorem squareWaveEnergy : waveRootMeanSquare ^ 2 = 1/2 := by
  obtain ⟨high, low⟩ := example_5_1_4_square.2 0
  rw [Int.cast_zero, zero_add] at high
  rw [Int.cast_zero, zero_add, zero_add] at low
  have unit : RiemannArea (fun _ => 1) 0 (1/2) (1/2) := by
    simpa using RiemannArea.constant (by norm_num : (0 : ℝ) ≤ 1/2) 1
  have zero := RiemannArea.zero (by norm_num : (0 : ℝ) ≤ 1/2)
  have area : ComplexArea 0 1 (fun t => squareWave t * conj (squareWave t)) (↑(1/2:ℝ)) := by
    simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos zero_le_one, ofReal_re, ofReal_im]
    refine ⟨squareWaveMask unit ?_ ?_, squareWaveMask zero ?_ ?_⟩
    · intro t ht
      simp [high t ht]
    · intro t ht
      simp [low t ht]
    · intro t ht
      simp [high t ht]
    · intro t ht
      simp [low t ht]
  rw [waveRootMeanSquare, waveInner, area.value, ofReal_re, Real.sq_sqrt (by norm_num)]

theorem waveErrorExpansion (hf : ContinuousPeriodic f) :
    waveError f = 1/2 + ContinuousPeriodicNorm ⟨f, hf⟩ ^ 2 - 2 * (waveInner f).re := by
  have firstHalf : (0 : ℝ) ≤ 1/2 := by norm_num
  have firstEnergy := continuousComponentArea (u := fun t => ‖f t‖ ^ 2)
    firstHalf (hf.2.norm.pow 2)
  have totalEnergy := squareIntegralArea hf.2
  have splitEnergy := totalEnergy.sumAtCut firstEnergy (rightErrorIntegral hf.2)
  have realPart := (continuousComplexArea firstHalf
    (show Continuous (fun t => conj (f t)) from hf.2.star)).1
  rw [Chapter03.ClosedIntervalArea, if_pos firstHalf] at realPart
  have constantArea : Chapter03.RiemannArea (fun _ => 1) 0 (1/2) (1/2) := by
    simpa using Chapter03.RiemannArea.constant firstHalf 1
  have expanded := (constantArea.add firstEnergy).add (realPart.scale (-2))
  have leftArea := leftErrorIntegral hf.2
  have expandedError : Chapter03.RiemannArea (fun t => ‖f t - 1‖ ^ 2) 0 (1/2)
      (1/2 + (∫ t in (0:ℝ)..(1/2), ‖f t‖ ^ 2) +
        -2 * (∫ t in (0:ℝ)..(1/2), conj (f t)).re) := by
    apply expanded.congr
    intro t _
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [waveError, waveInner, (squareWaveMaskInner hf.2).value,
    (p111_l33 hf).2.1, ← splitEnergy, leftArea.lower.unique expandedError.lower]
  ring

end

end Tao.Analysis2.Chapter05
