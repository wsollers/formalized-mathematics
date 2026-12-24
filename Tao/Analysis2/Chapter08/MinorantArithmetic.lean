import Tao.Analysis2.Chapter08.NonnegativeIntegral

/-! Proposition 8.2.6(b), Remark 8.2.8 and Exercise 8.2.2.
Scale the minorants in both directions. For the lower bound on
a sum, add two arbitrary minorants before taking suprema. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {s t : Coordinates n → ℝ}
variable {f g : Coordinates n → ℝ≥0∞}

theorem Minorant.scale (hs : Minorant Ω s f) {c : ℝ} (hc : 0 ≤ c) :
    Minorant Ω (fun x => c * s x) (fun x => ENNReal.ofReal c * f x) := by
  refine ⟨(lemma_8_1_3 hs.simple hs.simple c).2,
    fun x hx => mul_nonneg hc (hs.nonneg x hx),?_⟩
  intro x hx
  dsimp only
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul_right (hs.below x hx) _

theorem proposition_8_2_6_b (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ≥0∞)
    {c : ℝ} (hc : 0 < c) :
    nonnegativeIntegral Ω (fun x => ENNReal.ofReal c * f x) =
      ENNReal.ofReal c * nonnegativeIntegral Ω f := by
  apply le_antisymm
  · apply integralBound
    intro s hs
    have h := hs.scale (inv_pos.mpr hc).le
    simp only [← mul_assoc,← ENNReal.ofReal_mul (inv_pos.mpr hc).le,inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one,one_mul] at h
    have he := mul_le_mul_right (minorantBound h) (ENNReal.ofReal c)
    rwa [proposition_8_1_10_c hs.simple (inv_pos.mpr hc).le,← mul_assoc,
      ← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul] at he
  · unfold nonnegativeIntegral definition_8_2_2
    rw [ENNReal.mul_sSup]
    apply iSup₂_le
    rintro _ ⟨s,hs,rfl⟩
    rw [← proposition_8_1_10_c hs.simple hc.le]
    exact minorantBound (hs.scale hc.le)

abbrev NonnegativeIntegralScaling := @proposition_8_2_6_b

theorem Minorant.add (hs : Minorant Ω s f) (ht : Minorant Ω t g) :
    Minorant Ω (fun x => s x + t x) (fun x => f x + g x) := by
  refine ⟨(lemma_8_1_3 hs.simple ht.simple 0).1,
    fun x hx => add_nonneg (hs.nonneg x hx) (ht.nonneg x hx),?_⟩
  intro x hx
  dsimp only
  rw [ENNReal.ofReal_add (hs.nonneg x hx) (ht.nonneg x hx)]
  exact add_le_add (hs.below x hx) (ht.below x hx)

theorem exercise_8_2_2 (hΩ : Lebesgue Ω) (f g : Coordinates n → ℝ≥0∞) :
    nonnegativeIntegral Ω f + nonnegativeIntegral Ω g ≤
      nonnegativeIntegral Ω (fun x => f x + g x) := by
  have h (u : Coordinates n → ℝ≥0∞) : (minorIntegrals Ω u).Nonempty :=
    ⟨_,_,zeroMinorant hΩ u,rfl⟩
  unfold nonnegativeIntegral definition_8_2_2
  rw [ENNReal.sSup_add (h f)]
  apply iSup₂_le
  rintro _ ⟨s,hs,rfl⟩
  rw [ENNReal.add_sSup (h g)]
  apply iSup₂_le
  rintro _ ⟨t,ht,rfl⟩
  rw [← proposition_8_1_10_b hs.simple ht.simple hs.nonneg ht.nonneg]
  exact minorantBound (hs.add ht)

abbrev DirectSumLowerBound := @exercise_8_2_2
abbrev remark_8_2_8 := @exercise_8_2_2
abbrev NonnegativeSuperadditivity := @remark_8_2_8

end

end Tao.Analysis2.Chapter08
