import Tao.Analysis2.Chapter05.ComplexArea

/-! Definition 5.4.2, PDF 116. For each x take the complex
Riemann integral over the closed unit interval. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

/-- The formula on the underlying functions, used when continuity
and periodicity are supplied as separate hypotheses. -/
def PeriodicConvolution (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  complexDarbouxIntegral 0 1 (fun t => f t * g (x - t))

def definition_5_4_2 (f g : ContinuousPeriodicFunction) : ℝ → ℂ :=
  PeriodicConvolution f.val g.val

abbrev ContinuousPeriodicConvolution := definition_5_4_2

variable {f g : ℝ → ℂ}

theorem convolutionIntegrand (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    Continuous (fun t => f t * g (x - t)) :=
  hf.mul (hg.comp (continuous_const.sub continuous_id))

theorem periodicConvolutionBridge (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    PeriodicConvolution f g x = ∫ t in (0 : ℝ)..1, f t * g (x - t) :=
  (continuousComplexArea zero_le_one (convolutionIntegrand hf hg x)).value

/-- Both components of the product have Darboux integrals. Thus the
integral in Definition 5.4.2 exists at every real argument. -/
theorem periodicConvolutionArea (f g : ContinuousPeriodicFunction) (x : ℝ) :
    ComplexArea 0 1 (fun t => f.val t * g.val (x - t))
      (ContinuousPeriodicConvolution f g x) := by
  unfold ContinuousPeriodicConvolution definition_5_4_2
  rw [periodicConvolutionBridge f.property.2 g.property.2]
  exact continuousComplexArea zero_le_one (convolutionIntegrand f.property.2 g.property.2 x)

/-- Exercise 5.4.1, PDF 119. A sufficiently large integer translate
of any point lies strictly to the right of the supporting interval. -/
theorem exercise_5_4_1 (periodic : Periodic 1 f)
    (supported : ∃ a b : ℝ, ∀ x ∉ Set.Icc a b, f x = 0) : f = 0 := by
  obtain ⟨a, b, vanishes⟩ := supported
  funext x
  obtain ⟨k, large⟩ := exists_int_gt (b - x)
  have beyond : b < x + k := by
    rw [add_comm]
    exact sub_lt_iff_lt_add.mp large
  have outside : x + k ∉ Set.Icc a b := fun inside => beyond.not_ge inside.2
  exact (p108_l29 periodic k x).symm.trans (vanishes _ outside)

abbrev CompactPeriodicVanishes := @exercise_5_4_1

/-- Remark 5.4.3, PDF 116. The two convolution domains have no
nonzero function in common. Rescaling the argument reduces any
positive period to the unit period in Exercise 5.4.1. -/
theorem remark_5_4_3 {L : ℝ} (periodic : Periodic L f)
    (supported : ∃ a b : ℝ, ∀ x ∉ Set.Icc a b, f x = 0) : f = 0 := by
  obtain ⟨a, b, vanishes⟩ := supported
  have positive : 0 < L := periodic.1
  let scaled := fun y : ℝ => f (y * L)
  have unit : Periodic 1 scaled := by
    refine ⟨zero_lt_one, fun y => ?_⟩
    unfold scaled
    rw [add_mul, one_mul, periodic.2]
  have zero : scaled = 0 := by
    apply exercise_5_4_1 unit
    refine ⟨a / L, b / L, fun y outside => vanishes _ ?_⟩
    intro inside
    exact outside ⟨(div_le_iff₀ positive).mpr inside.1, (le_div_iff₀ positive).mpr inside.2⟩
  funext x
  have atPoint := congrFun zero (x / L)
  simpa [scaled, div_mul_cancel₀ x positive.ne'] using atPoint

abbrev SeparateConvolutionDomains := @remark_5_4_3

end

end Tao.Analysis2.Chapter05
