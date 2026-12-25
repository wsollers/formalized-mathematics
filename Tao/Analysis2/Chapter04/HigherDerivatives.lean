import Tao.Analysis2.Chapter04.RealAnalytic
import Tao.Analysis2.Chapter04.RepeatedExpansion

/-! Corollary 4.2.7 (PDF 83). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

variable {E : Set ℝ} {f : ℝ → ℝ}

theorem corollary_4_2_7 (h : RealAnalyticOn E f) :
    SmoothOn E f ∧ ∀ k, RealAnalyticOn E (DerivativeOn E f k) := by
  constructor
  · intro k j _ x hx
    obtain ⟨r,c,he⟩ := h.2 x hx
    exact ⟨_,(he.iterate j).hasSlope (memCentered.mpr (by simpa using he.1))⟩
  · refine fun k => ⟨h.1,fun x hx => ?_⟩
    obtain ⟨r,c,he⟩ := h.2 x hx
    exact ⟨r,_,he.iterate k⟩

abbrev AnalyticFunctionsSmoothWithAnalyticDerivatives := @corollary_4_2_7

end

end Tao.Analysis2.Chapter04
