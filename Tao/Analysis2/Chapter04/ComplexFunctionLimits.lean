import Tao.Analysis2.Chapter04.ComplexLimits

/-! Complex-valued functions (PDF 100, lines 49–52). The two real
components are defined on the original domain, which can be any type. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex

variable {X : Type*}

theorem p100_l49 (f : X → ℂ) : f = fun x => (f x).re + I * (f x).im := by
  funext x
  exact (ComplexReconstruction (f x)).2.2

abbrev ComplexFunctionComponents := @p100_l49

end

end Tao.Analysis2.Chapter04
