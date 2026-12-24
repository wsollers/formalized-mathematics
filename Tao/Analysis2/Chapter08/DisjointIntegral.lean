import Tao.Analysis2.Chapter08.SimpleIntegral

/-! Lemma 8.1.9. For every nonzero value, gather precisely
the pieces with that coefficient and use finite additivity.
Zero contributes zero on both sides even at infinite measure. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {I : Type} [Fintype I]

theorem p182_l40 (P : Pieces Ω I) (c : I → ℝ) {a : ℝ} (ha : a ≠ 0) :
    level Ω (P.sum c) a = ⋃ i ∈ Finset.univ.filter (fun i => c i = a), P.sets i := by
  ext x
  simp only [mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hx,he⟩
    rcases p182_l29 P c x with h|⟨i,hi,h⟩
    · exact (ha (he.symm.trans h)).elim
    · exact ⟨i,h.symm.trans he,hi⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨P.subset i hx,(P.sumOnPiece c hx).trans hi⟩

abbrev GatherCoefficientPieces := @p182_l40

theorem p182_l49 (P : Pieces Ω I) (c : I → ℝ) (a : ℝ) :
    ENNReal.ofReal a * outer (level Ω (P.sum c) a) =
      ∑ i with c i = a, ENNReal.ofReal (c i) * outer (P.sets i) := by
  by_cases ha : a = 0
  · subst a
    rw [ENNReal.ofReal_zero,zero_mul]
    exact (Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]).symm
  have h := finiteSplit univ P.measurable P.disjoint
    (Finset.univ.filter fun i => c i = a)
  simp only [univ_inter] at h
  rw [p182_l40 P c ha,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

abbrev WeightedCoefficientFiber := @p182_l49

theorem disjointSumFormula (P : Pieces Ω I) (c : I → ℝ) :
    simpleIntegral Ω (P.sum c) = ∑ i, ENNReal.ofReal (c i) * outer (P.sets i) := by
  let S := Finset.univ.image c
  have h : ∀ i ∈ Finset.univ, c i ∈ S := fun i hi => Finset.mem_image_of_mem c hi
  unfold simpleIntegral definition_8_1_6
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · simp_rw [p182_l49 P c]
    exact Finset.sum_fiberwise_of_maps_to h _
  · intro a ha
    change ENNReal.ofReal a * outer (level Ω (P.sum c) a) ≠ 0 at ha
    rw [p182_l49 P c] at ha
    by_contra hn
    exact ha (Finset.sum_eq_zero fun i hi =>
      (hn ((Finset.mem_filter.mp hi).2 ▸ h i (Finset.mem_univ i))).elim)

theorem lemma_8_1_9 (hΩ : Lebesgue Ω) (P : Pieces Ω I) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    SimpleOn Ω (P.sum c) ∧ (∀ x ∈ Ω, 0 ≤ P.sum c x) ∧
    simpleIntegral Ω (P.sum c) = ∑ i, ENNReal.ofReal (c i) * outer (P.sets i) :=
  ⟨P.simple hΩ c,fun x _ => P.sum_nonneg hc x,disjointSumFormula P c⟩

abbrev DisjointSimpleIntegral := @lemma_8_1_9

theorem integralOnPieces {f : Coordinates n → ℝ} (P : Pieces Ω I)
    (c : I → ℝ) (h : EqOn f (P.sum c) Ω) :
    simpleIntegral Ω f = ∑ i, ENNReal.ofReal (c i) * outer (P.sets i) :=
  (simpleIntegral_congr h).trans (disjointSumFormula P c)

end

end Tao.Analysis2.Chapter08
