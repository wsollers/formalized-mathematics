import Tao.Analysis2.Chapter06.CurveDerivatives

/-! The chain rule for a curve, PDF 143. Use one-component
rows for the parameter and then expand the derivative in the
standard basis. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Tao.Analysis1.Chapter09

variable {n m : ℕ} [NeZero n] [NeZero m] {t : ℝ}
variable {f L : RowVector n → RowVector m} {γ : ℝ → RowVector n} {w : RowVector n}

theorem curveChainRule (hf : HasTotalDerivative univ f (γ t) L) (hg : HasDerivAt γ w t) :
    HasDerivAt (f ∘ γ) (L w) t := by
  have h := (liftedDerivative (mem_univ _) (punctureAdheres t)).mpr
    (hasDerivWithinAt_univ.mpr hg)
  have hc := relativeChain (mapsTo_univ _ _) h hf
  have he : L ∘ curveLinear w = curveLinear (L w) := by
    funext u
    exact hf.2.2.1.2 w (u 0)
  rw [he] at hc
  apply hasDerivWithinAt_univ.mp
  exact (liftedDerivative (mem_univ _) (punctureAdheres t)).mp hc

theorem p143_l36 (hf : HasTotalDerivative univ f (γ t) L)
    (hg : ∀ j, HasDerivAt (fun s => γ s j) (w j) t) :
    (∀ j, HasPartial univ f (γ t) j (L (basisRow j))) ∧
    HasDerivAt (f ∘ γ) (∑ j, w j • L (basisRow j)) t := by
  rw [← p130_l27 hf.2.2.1]
  exact ⟨fun j => (p137_l29 (by simp) hf j).1,curveChainRule hf (rowDerivative.mpr hg)⟩

abbrev DerivativeAlongCurve := @p143_l36

end

end Tao.Analysis2.Chapter06
