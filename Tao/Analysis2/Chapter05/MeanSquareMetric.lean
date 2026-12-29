import Tao.Analysis2.Chapter05.NormComparison

/-! PDF 112–113. The second metric uses the same periodic subspace
as the uniform metric. Squaring or taking square roots transfers
convergence at zero between distance and integrated square error. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Filter Topology Chapter01 Chapter03

abbrev remark_5_2_8 := exercise_5_2_4
abbrev MeanSquareIsMetric := remark_5_2_8

theorem p112_l28 (F : ℕ → PeriodicMap) (f : PeriodicMap) :
    ConvergesIn MeanSquareDistance 1 F f ↔
    Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖values (F n) t - values f t‖^2) atTop (𝓝 0) := by
  rw [(p053_l03 exercise_5_2_4 F f).1]
  constructor
  · intro h
    have hv := h.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hv
    simp_rw [meanSquareDistanceSquared] at hv
    exact hv
  · intro h
    simp_rw [p112_l14]
    simpa only [Real.sqrt_zero] using h.sqrt

abbrev IntegratedSquareConvergence := p112_l28

theorem exercise_5_2_6_a (F : ℕ → PeriodicMap) (f : PeriodicMap)
    (ht : UniformLimitIn dist (fun n => values (F n)) (values f)) :
    ConvergesIn MeanSquareDistance 1 F f := by
  have hu := (proposition_3_4_4 (distLaws ℂ) (fun n => (F n).val) f.val).mpr ht
  intro ε hε
  obtain ⟨N,hN,h⟩ := hu ε hε
  refine ⟨N,hN,fun n hn => ?_⟩
  rw [meanSquareDistanceExtension]
  refine (extendedNormLeSup (differenceContinuous (F n) f)).2.trans ?_
  have he : PeriodicSup (values (F n) - values f) = PeriodicDistance (F n) f :=
    (p109_l35 _ _).symm
  rw [he]
  exact h n hn

abbrev UniformConvergenceImpliesMeanSquare := exercise_5_2_6_a

end

end Tao.Analysis2.Chapter05
