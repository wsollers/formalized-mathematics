import Tao.Analysis2.Chapter06.InvertibleJacobian
import Tao.Analysis2.Chapter06.RealInverse

/-! PDF 153. Apply the matrix criterion to the derivative matrix.
A cubic on the real line shows that a bijection may still have
a singular derivative. Its inverse cannot be differentiable at zero. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Function Set Tao.Analysis1.Chapter10

variable {n : ℕ} [NeZero n]

theorem p153_l22 {E : Set (RowVector n)} {f L : RowVector n → RowVector n}
    {D : Fin n → RowVector n → RowVector n} {x : RowVector n}
    (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L)
    (hp : ∀ j, HasPartial E f x j (D j x)) :
    L = matrixAction (derivativeMatrix D x) ∧
    (Bijective L ↔ IsUnit (derivativeMatrix D x)) ∧
    (Bijective L ↔ (derivativeMatrix D x).det ≠ 0) := by
  have he (j) : D j x = L (basisRow j) :=
    tendsto_nhds_unique (hp j).2 (p137_l29 hx hd j).1.2
  have hm : L = matrixAction (derivativeMatrix D x) := by
    rw [← p140_l35]
    funext v
    simp only [partialLinearization,p138_l03,he]
    exact p130_l27 hd.2.2.1 v
  exact ⟨hm,by rw [hm,p153_l21],p153_l23 hm⟩

abbrev InvertibleJacobian := @p153_l22

theorem p153_l30 : Bijective (fun t : ℝ => t^3) ∧ HasDerivAt (fun t : ℝ => t^3) 0 0 ∧
    ¬ DifferentiableAt ℝ (invFun (fun t : ℝ => t^3)) 0 := by
  let f := fun t : ℝ => t^3
  have hb : Bijective f := by
    refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective,fun y => ?_⟩
    have hu (t : ℝ) (ht : 0 ≤ t) : (t ^ ((3:ℝ)⁻¹)) ^ 3 = t := by
      simpa using Real.rpow_inv_natCast_pow ht (show (3:ℕ) ≠ 0 by decide)
    rcases le_total 0 y with h|h
    · exact ⟨_,hu _ h⟩
    · refine ⟨-((-y)^((3:ℝ)⁻¹)),?_⟩
      unfold f
      rw [(by decide : Odd 3).neg_pow,hu _ (neg_nonneg.mpr h),neg_neg]
  have hd : HasDerivAt f 0 0 := by
    change HasDerivAt ((fun t : ℝ => t)^3) 0 0
    simpa using (hasDerivAt_id' (0:ℝ)).pow 3
  refine ⟨hb,hd,fun h => ?_⟩
  have he : f 0 = 0 := by simp [f]
  have hi : InvOn (invFun f) f univ univ :=
    ⟨fun _ _ => leftInverse_invFun hb.1 _,fun _ _ => rightInverse_invFun hb.2 _⟩
  exact (lemma_10_4_1 (mapsTo_univ f univ) (mapsTo_univ _ _) hi he
    (wholeD.mpr hd) (wholeD.mpr h.hasDerivAt)).2.2.1 rfl

abbrev CubicBijectiveAtSingularDerivative := p153_l30

end

end Tao.Analysis2.Chapter06
