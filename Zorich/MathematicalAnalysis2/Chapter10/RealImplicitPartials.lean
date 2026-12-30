import Zorich.MathematicalAnalysis2.Chapter10.ScalarSecondImplicitDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

-- PDF 121:38–62. Ordinary derivatives in one variable, with
-- the other variable held fixed at the point in question.
def realPartialX (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := deriv (fun t => F (t,q.2)) q.1
def realPartialY (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := deriv (fun t => F (q.1,t)) q.2

variable {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

theorem realPartialValues {D : ℝ × ℝ →L[ℝ] ℝ} (derivative : HasFDerivAt F D p) :
    realPartialX F p = D (1,0) ∧ realPartialY F p = D (0,1) := by
  have first : HasFDerivAt (fun u => F (u,p.2)) (firstPartialOperator D) p.1 :=
    derivative.comp p.1 ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
  have second : HasFDerivAt (fun v => F (p.1,v)) (secondPartialOperator D) p.2 :=
    derivative.comp p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) p.2))
  exact ⟨first.hasDerivAt.deriv, second.hasDerivAt.deriv⟩

-- Restrict the argument of F′ to a fixed unit vector, then vary
-- the base point. The two possible orders of mixed partials are kept.
theorem realSecondPartialValues
    (first : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q)
    (second : DifferentiableAt ℝ (fderiv ℝ F) p) :
    let H := fderiv ℝ (fderiv ℝ F) p
    realPartialX (realPartialX F) p = H (1,0) (1,0) ∧
    realPartialY (realPartialX F) p = H (0,1) (1,0) ∧
    realPartialX (realPartialY F) p = H (1,0) (0,1) ∧
    realPartialY (realPartialY F) p = H (0,1) (0,1) := by
  intro H
  let evaluate := ContinuousLinearMap.apply ℝ ℝ (E := ℝ × ℝ)
  have dx : HasFDerivAt (realPartialX F) ((evaluate (1,0)).comp H) p := by
    apply ((evaluate (1,0)).hasFDerivAt.comp p second.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [first] with q atPoint
    exact (realPartialValues atPoint.hasFDerivAt).1
  have dy : HasFDerivAt (realPartialY F) ((evaluate (0,1)).comp H) p := by
    apply ((evaluate (0,1)).hasFDerivAt.comp p second.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [first] with q atPoint
    exact (realPartialValues atPoint.hasFDerivAt).2
  exact ⟨(realPartialValues dx).1, (realPartialValues dx).2, realPartialValues dy⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
