import Tao.Analysis2.Chapter03.Pointwise
import Tao.Analysis2.Chapter04.ComplexLimits

/-! Complex-valued functions (PDF 100, lines 49–54). The two real
components are defined on the original domain, which can be any type. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Complex

variable {X : Type*}

theorem p100_l49 (f : X → ℂ) : f = fun x => (f x).re + I * (f x).im := by
  funext x
  exact (ComplexReconstruction (f x)).2.2

abbrev ComplexFunctionComponents := @p100_l49

/-- Apply the sequence criterion separately at each point of the domain. -/
theorem p100_l52_pointwise (F : ℕ → X → ℂ) (f : X → ℂ) :
    PointwiseIn complexDistance F f ↔
    PointwiseIn RealDistance (fun n x => (F n x).re) (fun x => (f x).re) ∧
    PointwiseIn RealDistance (fun n x => (F n x).im) (fun x => (f x).im) := by
  constructor
  · intro converges
    have components (x : X) :=
      (lemma_4_6_13 (fun n => F n x) (f x)).mp (converges x)
    exact ⟨fun x => (remark_1_1_15 _ _ _).mpr (components x).1,
      fun x => (remark_1_1_15 _ _ _).mpr (components x).2⟩
  · rintro ⟨realPart, imaginaryPart⟩ x
    apply (lemma_4_6_13 (fun n => F n x) (f x)).mpr
    exact ⟨(remark_1_1_15 _ _ _).mp (realPart x),
      (remark_1_1_15 _ _ _).mp (imaginaryPart x)⟩

abbrev PointwiseByComplexComponents := @p100_l52_pointwise

end

end Tao.Analysis2.Chapter04
