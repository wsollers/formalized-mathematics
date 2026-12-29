import Tao.Analysis2.Chapter05.ContinuousNormLaws

/-! PDF 112. The L² and uniform distances use the same periodic
subspace. Take the root mean square of the pointwise difference. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

abbrev PeriodicMap := ↥periodicSubspace
abbrev values (f : PeriodicMap) : ℝ → ℂ := f.val.val

theorem differenceContinuous (f g : PeriodicMap) :
    ContinuousPeriodic (values f - values g) :=
  (lemma_5_1_5_b f.property g.property 0).2.1

def p112_l13 (f g : PeriodicMap) : ℝ :=
  ContinuousPeriodicNorm ⟨values f - values g, differenceContinuous f g⟩

abbrev MeanSquareDistance := p112_l13

/-- PDF 112. Apply the root mean square formula to the difference. -/
theorem p112_l14 (f g : PeriodicMap) :
    MeanSquareDistance f g =
      Real.sqrt (∫ t in (0 : ℝ)..1, ‖values f t - values g t‖ ^ 2) :=
  (p111_l33 (differenceContinuous f g)).1

abbrev DistanceByIntegratedSquare := p112_l14

theorem meanSquareDistanceSquared (f g : PeriodicMap) :
    MeanSquareDistance f g ^ 2 = squareIntegral (values f - values g) :=
  (p111_l33 (differenceContinuous f g)).2.1

theorem meanSquareDistanceArea (f g : PeriodicMap) :
    Chapter03.RiemannArea (fun x => ‖values f x - values g x‖ ^ 2)
      0 1 (MeanSquareDistance f g ^ 2) := by
  rw [meanSquareDistanceSquared]
  exact squareIntegralArea (differenceContinuous f g).2

end

end Tao.Analysis2.Chapter05
