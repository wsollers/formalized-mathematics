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

/-- PDF 111. In the self inner product the integrand is the
squared modulus. Nonnegativity permits squaring the real root. -/
theorem p111_l33 {f : ℝ → ℂ} (periodic : ContinuousPeriodic f) :
    ContinuousPeriodicNorm ⟨f, periodic⟩ = Real.sqrt (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ∧
    ContinuousPeriodicNorm ⟨f, periodic⟩ ^ 2 = squareIntegral f ∧
    ContinuousPeriodicInner ⟨f, periodic⟩ ⟨f, periodic⟩ =
      ((ContinuousPeriodicNorm ⟨f, periodic⟩ ^ 2 : ℝ) : ℂ) := by
  have nonnegative := (lemma_5_2_5_b periodic).2.1
  rw [continuousInnerSelf periodic, Complex.ofReal_re] at nonnegative
  rw [ContinuousPeriodicNorm, p111_l20, continuousInnerSelf periodic, Complex.ofReal_re,
    Real.sq_sqrt nonnegative]
  exact ⟨rfl, rfl, rfl⟩

abbrev RootMeanSquareFormula := @p111_l33

/-- The root mean square is the nonnegative square root, PDF 111. -/
theorem p111_l43 (f : ContinuousPeriodicFunction) : 0 ≤ ContinuousPeriodicNorm f := by
  rw [(p111_l33 f.property).1]
  exact Real.sqrt_nonneg _

abbrev PeriodicNormNonnegative := p111_l43

end Tao.Analysis2.Chapter05
