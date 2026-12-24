import Tao.Analysis2.Chapter08.RestrictedIntegral

/-! Proposition 8.2.6(d). Remove the null exceptional set from
each level of a minorant, then take the supremum. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω A : Set (Coordinates n)} {f g : Coordinates n → ℝ≥0∞}

theorem removeNull (h : outer A = 0) (B : Set (Coordinates n)) :
    outer (B \ A) = outer B := by
  have hi : outer (B ∩ A) = 0 :=
    le_antisymm ((lemma_7_2_5_vii inter_subset_right).trans_eq h) bot_le
  have he := lemma_7_4_4_f h B
  rwa [hi,zero_add,eq_comm] at he

theorem simpleRemoveNull (h : outer A = 0) (Ω : Set (Coordinates n))
    (s : Coordinates n → ℝ) : simpleIntegral (Ω \ A) s = simpleIntegral Ω s := by
  unfold simpleIntegral definition_8_1_6
  apply finsum_congr
  intro a
  have he : level (Ω \ A) s a = level Ω s a \ A := by
    ext x
    simp only [level,mem_setOf_eq,mem_sdiff]
    tauto
  rw [he,removeNull h]

theorem integralRemoveNull (hΩ : Lebesgue Ω) (h : outer A = 0)
    (f : Coordinates n → ℝ≥0∞) :
    nonnegativeIntegral (Ω \ A) f = nonnegativeIntegral Ω f := by
  refine le_antisymm (restrictionLe hΩ sdiff_subset _) (integralBound ?_)
  intro s hs
  rw [← simpleRemoveNull h]
  exact minorantBound ⟨restrictSimple hs.simple (measurableDifference hΩ
    (lemma_7_4_4_f h)) sdiff_subset,fun x hx => hs.nonneg x hx.1,fun x hx => hs.below x hx.1⟩

theorem proposition_8_2_6_d (hΩ : Lebesgue Ω) (h : AlmostEvery Ω (fun x => f x = g x)) :
    nonnegativeIntegral Ω f = nonnegativeIntegral Ω g := by
  let A := {x ∈ Ω | f x ≠ g x}
  have hz : outer A = 0 := h
  rw [← integralRemoveNull hΩ hz f,← integralRemoveNull hΩ hz g]
  exact integralCongr fun _ hx => Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩

abbrev NonnegativeIntegralAlmostEverywhere := @proposition_8_2_6_d

theorem remark_8_2_7 (hΩ : Lebesgue Ω) (h : outer A = 0)
    (he : EqOn f g (Ω \ A)) :
    nonnegativeIntegral Ω f = nonnegativeIntegral Ω g := by
  rw [← integralRemoveNull hΩ h f,← integralRemoveNull hΩ h g]
  exact integralCongr he

abbrev IntegralIgnoresNullChanges := @remark_8_2_7

theorem p186_l37 {f g : Coordinates 1 → ℝ≥0∞}
    (he : EqOn f g (univ \ onLine rationalPoints)) :
    nonnegativeIntegral univ f = nonnegativeIntegral univ g :=
  remark_8_2_7 p171_l33.2 example_7_2_9 he

abbrev IntegralIgnoresRationalChanges := @p186_l37

end

end Tao.Analysis2.Chapter08
