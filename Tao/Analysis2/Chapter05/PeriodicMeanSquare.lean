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

end

end Tao.Analysis2.Chapter05
