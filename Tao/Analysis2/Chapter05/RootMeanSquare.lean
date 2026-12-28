import Tao.Analysis2.Chapter05.InnerProductLinearity

/-! The L² norm on C(ℝ/ℤ; ℂ), PDF 111. Lemma 5.2.5(b) makes the
self inner product real and nonnegative, so take the real square root. -/

namespace Tao.Analysis2.Chapter05

open scoped ComplexConjugate

noncomputable def p111_l20 (f : ContinuousPeriodicFunction) : ℝ :=
  Real.sqrt (ContinuousPeriodicInner f f).re

noncomputable abbrev ContinuousPeriodicNorm := p111_l20

/-- The integral under the square root is real and nonnegative. -/
theorem continuousPeriodicNormIntegral (f : ContinuousPeriodicFunction) :
    let integral := complexDarbouxIntegral 0 1 (fun x => f.val x * conj (f.val x))
    integral.im = 0 ∧ 0 ≤ integral.re ∧ ContinuousPeriodicNorm f = Real.sqrt integral.re := by
  dsimp only
  rw [(remark_5_2_4 f.property f.property).value]
  have positive := lemma_5_2_5_b f.property
  exact ⟨positive.1, positive.2.1, rfl⟩

end Tao.Analysis2.Chapter05
