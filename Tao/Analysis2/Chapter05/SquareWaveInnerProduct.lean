import Tao.Analysis2.Chapter05.MeanSquareIncomplete
import Tao.Analysis2.Chapter05.PlancherelTheorem

/-! The extension mentioned on PDF 115. The step function is the
indicator of the first half of each period. Reduce integration
against it to integration over that half, accounting for the endpoint
values in the Riemann integral of Volume I. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Complex Tao.Analysis1.Chapter11
open scoped ComplexConjugate

variable {f : ℝ → ℂ}

theorem squareWaveMask {u v : ℝ → ℝ} {b : ℝ} (hu : RI (Icc 0 (1/2)) u b)
    (hl : EqOn v u (Ico 0 (1/2))) (hr : EqOn v (fun _ => 0) (Ico (1/2) 1)) :
    RI (Icc 0 1) v b := by
  have ha : RI (Ico 0 (1/2)) v b := hu.dropRight.congr hl.symm
  have hz : RI (Ico (1/2) 1) (fun _ => 0) 0 := by
    simpa using (RIcc (show (1/2:ℝ) ≤ 1 by norm_num) 0).dropRight
  have hb : RI (Ico (1/2) 1) v 0 := hz.congr hr.symm
  have hw := ha.join hb boxCO (positiveId _)
    (show Ico (0:ℝ) (1/2) ∪ Ico (1/2) 1 = Ico 0 1 by ext; simp; grind)
    (disjoint_left.mpr (fun _ hx hy => hx.2.not_ge hy.1))
  have ht := hw.join (remark_11_3_8 (subsingleton_singleton (a := (1:ℝ))) _)
    boxCC (positiveId _) (show Ico (0:ℝ) 1 ∪ {1} = Icc 0 1 by ext; simp)
    (by rw [disjoint_left]; simp; grind)
  simpa only [add_zero] using ht

theorem squareWaveMaskInner (hf : Continuous f) :
    ComplexRI 0 1 (fun t => squareWave t * conj (f t))
      (∫ t in (0:ℝ)..(1/2), conj (f t)) := by
  obtain ⟨hl,hr⟩ := example_5_1_4_square.2 0
  rw [Int.cast_zero,zero_add] at hl
  rw [Int.cast_zero,zero_add,zero_add] at hr
  have hi := continuousComplexIntegral (show (0:ℝ) ≤ 1/2 by norm_num)
    (show Continuous (fun t => conj (f t)) from hf.star)
  refine ⟨squareWaveMask hi.1 ?_ ?_,squareWaveMask hi.2 ?_ ?_⟩
  · intro t ht
    simp [hl t ht]
  · intro t ht
    simp [hr t ht]
  · intro t ht
    simp [hl t ht]
  · intro t ht
    simp [hr t ht]

theorem squareWaveEnergy : PeriodicNorm squareWave ^ 2 = 1/2 := by
  obtain ⟨hl,hr⟩ := example_5_1_4_square.2 0
  rw [Int.cast_zero,zero_add] at hl
  rw [Int.cast_zero,zero_add,zero_add] at hr
  have h₁ : RI (Icc 0 (1/2)) (fun _ => 1) (1/2) := by
    simpa using RIcc (show (0:ℝ) ≤ 1/2 by norm_num) 1
  have h₀ : RI (Icc 0 (1/2)) (fun _ => 0) 0 := by
    simpa using RIcc (show (0:ℝ) ≤ 1/2 by norm_num) 0
  have h : ComplexRI 0 1 (fun t => squareWave t * conj (squareWave t)) (↑(1/2:ℝ)) := by
    unfold ComplexRI
    rw [ofReal_re,ofReal_im]
    refine ⟨squareWaveMask h₁ ?_ ?_,squareWaveMask h₀ ?_ ?_⟩
    · intro t ht
      simp [hl t ht]
    · intro t ht
      simp [hr t ht]
    · intro t ht
      simp [hl t ht]
    · intro t ht
      simp [hr t ht]
  rw [PeriodicNorm,PeriodicInner,complexIntegralValue h,
    ofReal_re,Real.sq_sqrt (by norm_num)]

theorem waveErrorExpansion (hf : ContinuousPeriodic f) :
    waveError f = 1/2 + PeriodicNorm f ^ 2 - 2 * (PeriodicInner squareWave f).re := by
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
  rw [waveError, PeriodicInner, complexIntegralValue (squareWaveMaskInner hf.2),
    (extendedNormFormula hf).2.1, ← splitEnergy, leftArea.lower.unique expandedError.lower]
  ring

end

end Tao.Analysis2.Chapter05
