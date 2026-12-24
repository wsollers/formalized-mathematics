import Tao.Analysis2.Chapter08.InfiniteValues
import Tao.Analysis2.Chapter08.MovingBump

/-! Lemma 8.2.15 and Exercise 8.2.5. The sum of indicators has
finite integral, so the infinite-membership locus is null. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} [NeZero n] {A : ℕ → Set (Coordinates n)}

theorem p191_l27 (hm : ∀ k, Lebesgue (A k)) :
    NonnegativeMeasurable univ (fun x => ∑' k, indicatorValue (A k) x) ∧
    nonnegativeIntegral univ (fun x => ∑' k, indicatorValue (A k) x) = ∑' k, outer (A k) := by
  have h (k) := indicatorFacts p171_l33.2 (hm k) (subset_univ _)
  obtain ⟨hs,he⟩ := corollary_8_2_11 (f := fun k => indicatorValue (A k)) (fun k => (h k).1)
  exact ⟨hs,he.trans (tsum_congr fun k => (h k).2)⟩

abbrev IndicatorSeriesIntegral := @p191_l27

omit [NeZero n] in
theorem infiniteVisits {x : Coordinates n} (h : {k | x ∈ A k}.Infinite) :
    (∑' k, indicatorValue (A k) x) = ∞ := by
  let J := {k | x ∈ A k}
  letI : Infinite J := h.to_subtype
  have he (i : J) : indicatorValue (A i.val) x = 1 :=
    indicator_of_mem i.property (fun _ => (1:ℝ≥0∞))
  have ht := ENNReal.tsum_comp_le_tsum_of_injective
    (f := (Subtype.val : J → ℕ)) Subtype.val_injective (fun k => indicatorValue (A k) x)
  simp_rw [he] at ht
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at ht
  exact top_unique ht

theorem lemma_8_2_15 (hm : ∀ k, Lebesgue (A k)) (hs : (∑' k, outer (A k)) < ∞) :
    outer {x | {k | x ∈ A k}.Infinite} = 0 ∧
    AlmostEvery univ (fun x => {k | x ∈ A k}.Finite) := by
  obtain ⟨hf,he⟩ := p191_l27 hm
  have hz := lemma_8_2_14 hf (he.trans_lt hs)
  have hsub : {x | {k | x ∈ A k}.Infinite} ⊆
      {x ∈ univ | (∑' k, indicatorValue (A k) x) = ∞} :=
    fun _ h => ⟨mem_univ _,infiniteVisits h⟩
  have h := le_antisymm ((lemma_7_2_5_vii hsub).trans_eq hz) bot_le
  refine ⟨h,?_⟩
  have he : {x ∈ univ | ¬ {k | x ∈ A k}.Finite} = {x | {k | x ∈ A k}.Infinite} := by
    ext x
    exact ⟨fun hx => hx.2,fun hx => ⟨mem_univ _,hx⟩⟩
  unfold AlmostEvery p183_l27
  rw [he]
  exact h

abbrev BorelCantelli := @lemma_8_2_15
abbrev exercise_8_2_5 := @lemma_8_2_15
abbrev VerifyBorelCantelli := @exercise_8_2_5

end

end Tao.Analysis2.Chapter08
