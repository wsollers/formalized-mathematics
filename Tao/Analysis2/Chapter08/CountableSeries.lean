import Tao.Analysis2.Chapter08.NonnegativeSeries

/-! PDF 202. Reindex an at most countable cover by a subset of
the natural numbers, padding unused indices by zero. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)} {J : Type} [Countable J]

theorem countableSeries (hΩ : Lebesgue Ω) {g : J → Coordinates n → ℝ≥0∞}
    (hg : ∀ j, NonnegativeMeasurable Ω (g j)) :
    NonnegativeMeasurable Ω (fun x => ∑' j, g j x) ∧
    nonnegativeIntegral Ω (fun x => ∑' j, g j x) = ∑' j, nonnegativeIntegral Ω (g j) := by
  obtain ⟨r,hr⟩ := exists_injective_nat J
  let F := Function.extend r g (fun _ _ => 0)
  have h₁ (j) : F (r j) = g j := hr.extend_apply g (fun _ _ => 0) j
  have h₂ (k) (hk : k ∉ range r) : F k = fun _ => 0 :=
    Function.extend_apply' g (fun _ _ => 0) k hk
  have hm (k) : NonnegativeMeasurable Ω (F k) := by
    by_cases hk : k ∈ range r
    · obtain ⟨j,rfl⟩ := hk
      rw [h₁]
      exact hg j
    rw [h₂ k hk]
    simpa using castSimpleMeasurable (zeroSimple hΩ) (fun _ _ => le_rfl)
  have he : (fun x => ∑' j, g j x) = (fun x => ∑' k, F k x) := by
    funext x
    simp_rw [← h₁]
    apply hr.tsum_eq (f := fun k => F k x)
    intro k hk
    by_contra h
    exact hk (congrFun (h₂ k h) x)
  rw [he]
  refine ⟨(corollary_8_2_11 hm).1,(corollary_8_2_11 hm).2.trans ?_⟩
  simp_rw [← h₁]
  symm
  apply hr.tsum_eq (f := fun k => nonnegativeIntegral Ω (F k))
  intro k hk
  by_contra h
  exact hk ((congrArg (nonnegativeIntegral Ω) (h₂ k h)).trans (integralZero hΩ))

end

end Tao.Analysis2.Chapter08
