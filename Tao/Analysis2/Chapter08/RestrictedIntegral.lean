import Tao.Analysis2.Chapter08.NonnegativeIntegral

/-! Proposition 8.2.6(e). The extension by zero of a simple
function has the same positive level sets as the original. Use
this first, then pass to the minorants in both directions. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)} {s : Coordinates n → ℝ}
variable {f : Coordinates n → ℝ≥0∞}

theorem extendSimple (hΩ : Lebesgue Ω) (hs : SimpleOn E s) (hsub : E ⊆ Ω) :
    SimpleOn Ω (E.indicator s) := by
  constructor
  · intro V hv
    by_cases h : (0:ℝ) ∈ V
    · have he : Ω ∩ E.indicator s ⁻¹' V = (E ∩ s ⁻¹' V) ∪ (Ω \ E) := by
        ext x
        by_cases hx : x ∈ E
        · simp [hx,hsub hx]
        · simp [hx,h]
      rw [he]
      exact (lemma_7_4_4_c (hs.1 V hv)
        (measurableDifference hΩ (measurableDomain hs.1))).2
    · have he : Ω ∩ E.indicator s ⁻¹' V = E ∩ s ⁻¹' V := by
        ext x
        by_cases hx : x ∈ E
        · simp [hx,hsub hx]
        · simp [hx,h]
      rw [he]
      exact hs.1 V hv
  · refine (hs.2.insert 0).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    by_cases he : x ∈ E
    · rw [indicator_of_mem he]
      exact mem_insert_of_mem _ (mem_image_of_mem s he)
    · rw [indicator_of_notMem he]
      exact mem_insert _ _

theorem p191_l13 (s : Coordinates n → ℝ) (hsub : E ⊆ Ω) :
    simpleIntegral E s = simpleIntegral Ω (E.indicator s) := by
  unfold simpleIntegral definition_8_1_6
  apply finsum_congr
  intro a
  by_cases ha : a = 0
  · simp [ha]
  have he : level E s a = level Ω (E.indicator s) a := by
    ext x
    by_cases hx : x ∈ E
    · simp [level,hx,hsub hx]
    · simp [level,hx,Ne.symm ha]
  rw [he]

abbrev SimpleIntegralExtensionByZero := @p191_l13

theorem restrictionLe (hΩ : Lebesgue Ω) (hsub : E ⊆ Ω)
    (f : Coordinates n → ℝ≥0∞) :
    nonnegativeIntegral E f ≤ nonnegativeIntegral Ω f := by
  apply integralBound
  intro s hs
  rw [p191_l13 s hsub]
  refine minorantBound ⟨extendSimple hΩ hs.simple hsub,?_,?_⟩
  · intro x _
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact hs.nonneg x hx
    · simp [hx]
  · intro x _
    dsimp only
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact hs.below x hx
    · simp [hx]

theorem proposition_8_2_6_e (hΩ : Lebesgue Ω) (he : Lebesgue E) (hsub : E ⊆ Ω)
    (f : Coordinates n → ℝ≥0∞) :
    nonnegativeIntegral E f = nonnegativeIntegral Ω (E.indicator f) ∧
    nonnegativeIntegral E f ≤ nonnegativeIntegral Ω f := by
  refine ⟨le_antisymm ?_ ?_,restrictionLe hΩ hsub f⟩
  · have heq : EqOn f (E.indicator f) E := fun _ hx => (indicator_of_mem hx _).symm
    exact (integralCongr heq).le.trans (restrictionLe hΩ hsub _)
  apply integralBound
  intro s hs
  have heq : EqOn s (E.indicator s) Ω := by
    intro x hx
    by_cases hy : x ∈ E
    · exact (indicator_of_mem hy _).symm
    rw [indicator_of_notMem hy]
    have hb := hs.below x hx
    simp only [indicator_of_notMem hy] at hb
    exact le_antisymm ((ENNReal.ofReal_eq_zero.mp (le_antisymm hb bot_le))) (hs.nonneg x hx)
  rw [simpleIntegral_congr heq,← p191_l13 s hsub]
  refine minorantBound ⟨restrictSimple hs.simple he hsub,fun x hx => hs.nonneg x (hsub hx),?_⟩
  intro x hx
  simpa [hx] using hs.below x (hsub hx)

abbrev IntegralRestrictionByIndicator := @proposition_8_2_6_e

end

end Tao.Analysis2.Chapter08
