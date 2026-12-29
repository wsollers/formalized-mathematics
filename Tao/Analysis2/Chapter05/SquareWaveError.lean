import Tao.Analysis2.Chapter05.MeanSquareMetric
import Tao.Analysis2.Chapter05.NormComparison
import Tao.Analysis2.Chapter05.PeriodicNormLaws

/-! Exercise 5.2.5 (PDF 113). Use the Riemann integral also for
the discontinuous target. Dropping the right endpoint of each
half-period makes the two integrands continuous on the pieces.
The final singleton contributes zero. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter01 Tao.Analysis1.Chapter11

variable {f g h : ℝ → ℂ}

def squaredError (f g : ℝ → ℂ) (x : ℝ) := ‖f x - g x‖^2

def leftError (f : ℝ → ℂ) := ∫ t in (0:ℝ)..(1/2), ‖f t - 1‖^2

def rightError (f : ℝ → ℂ) := ∫ t in (1/2:ℝ)..1, ‖f t‖^2

def waveError (f : ℝ → ℂ) := leftError f + rightError f

theorem leftErrorIntegral (hf : Continuous f) :
    RI (Icc 0 (1/2)) (fun t => ‖f t - 1‖^2) (leftError f) :=
  continuousRealIntegral (by norm_num)
    (show Continuous (fun t => ‖f t - 1‖^2) by fun_prop)

theorem rightErrorIntegral (hf : Continuous f) :
    RI (Icc (1/2) 1) (fun t => ‖f t‖^2) (rightError f) :=
  continuousRealIntegral (by norm_num) (hf.norm.pow 2)

theorem waveErrorIntegral (hf : Continuous f) :
    RI (Icc 0 1) (squaredError f squareWave) (waveError f) := by
  obtain ⟨hl,hr⟩ := example_5_1_4_square.2 0
  rw [Int.cast_zero,zero_add] at hl
  rw [Int.cast_zero,zero_add,zero_add] at hr
  have hu : RI (Ico 0 (1/2)) (squaredError f squareWave) (leftError f) := by
    apply (leftErrorIntegral hf).dropRight.congr
    intro t ht
    simp only [squaredError,hl t ht]
  have hv : RI (Ico (1/2) 1) (squaredError f squareWave) (rightError f) := by
    apply (rightErrorIntegral hf).dropRight.congr
    intro t ht
    simp only [squaredError,hr t ht,sub_zero]
  have hw := hu.join hv boxCO (positiveId _)
    (show Ico (0:ℝ) (1/2) ∪ Ico (1/2) 1 = Ico 0 1 by ext; simp; grind)
    (disjoint_left.mpr (fun _ hx hy => hx.2.not_ge hy.1))
  have ht := hw.join (remark_11_3_8 (subsingleton_singleton (a := (1:ℝ))) _)
    boxCC (positiveId _) (show Ico (0:ℝ) 1 ∪ {1} = Icc 0 1 by ext; simp)
    (by rw [disjoint_left]; simp; grind)
  rwa [add_zero] at ht

theorem waveErrorPositive (hf : Continuous f) : 0 < waveError f := by
  have hl := (leftErrorIntegral hf).nonneg (fun _ _ => sq_nonneg _)
  have hr := (rightErrorIntegral hf).nonneg (fun _ _ => sq_nonneg _)
  by_cases h : f (1/2) = 0
  · have hp : 0 < leftError f := by
      apply intervalIntegral.integral_pos (by norm_num)
        (show ContinuousOn (fun x => ‖f x - 1‖^2) _ by fun_prop)
        (fun _ _ => sq_nonneg _)
      exact ⟨1/2,⟨by norm_num,le_rfl⟩,by rw [h]; simp⟩
    exact add_pos_of_pos_of_nonneg hp hr
  · have hp : 0 < rightError f :=
      intervalIntegral.integral_pos (by norm_num) (hf.norm.pow 2).continuousOn
        (fun _ _ => sq_nonneg _) ⟨1/2,⟨le_rfl,by norm_num⟩,pow_pos (norm_pos_iff.mpr h) 2⟩
    exact add_pos_of_nonneg_of_pos hl hp

theorem squaredTriangle (x y z : ℂ) :
    ‖x-z‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖y-z‖^2 := by
  have ht := dist_triangle x y z
  simp only [dist_eq_norm] at ht
  have h := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖x-y‖ - ‖y-z‖)]

theorem meanDistanceIntegral (f g : PeriodicMap) :
    RI (Icc 0 1) (squaredError (values f) (values g)) (MeanSquareDistance f g ^ 2) := by
  rw [meanSquareDistanceSquared]
  exact continuousRealIntegral zero_le_one ((differenceContinuous f g).2.norm.pow 2)

theorem compareWaveErrors (f g : PeriodicMap) :
    MeanSquareDistance f g ^ 2 ≤ 2 * waveError (values f) + 2 * waveError (values g) ∧
    waveError (values g) ≤ 2 * MeanSquareDistance f g ^ 2 + 2 * waveError (values f) := by
  have hf := waveErrorIntegral (show Continuous (values f) from f.property.2)
  have hg := waveErrorIntegral (show Continuous (values g) from g.property.2)
  have hd := meanDistanceIntegral f g
  constructor
  · apply hd.mono ((hf.scale 2).add (hg.scale 2))
    intro t _
    have h := squaredTriangle (values f t) (squareWave t) (values g t)
    rwa [norm_sub_rev (squareWave t)] at h
  · apply hg.mono ((hd.scale 2).add (hf.scale 2))
    intro t _
    have h := squaredTriangle (values g t) (values f t) (squareWave t)
    rwa [norm_sub_rev (values g t) (values f t)] at h

end

end Tao.Analysis2.Chapter05
