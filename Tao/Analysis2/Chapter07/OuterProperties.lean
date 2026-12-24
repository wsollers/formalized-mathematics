import Tao.Analysis2.Chapter07.BoxCovers
import Mathlib.Analysis.SpecificLimits.Basic

/-! Lemma 7.2.5 and Exercise 7.2.1, PDFs 162–163 and 168.
For a finite total outer measure give the jth cover a geometric
error allowance and use a countable family of countable covers. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ}

theorem lemma_7_2_5_v : outer (∅ : Set (Coordinates n)) = 0 := by
  have h : Covers (fun _ : Empty => unitBox n) ∅ := empty_subset _
  exact le_antisymm (by simpa using outer_le_cost h) bot_le

abbrev EmptyOuterMeasure := @lemma_7_2_5_v

theorem lemma_7_2_5_vi (s : Set (Coordinates n)) : 0 ≤ outer s ∧ outer s ≤ ∞ :=
  ⟨bot_le,le_top⟩

abbrev OuterRange := @lemma_7_2_5_vi

theorem lemma_7_2_5_vii {s t : Set (Coordinates n)} (h : s ⊆ t) :
    outer s ≤ outer t := by
  refine le_outer fun A ha => outer_le_cost (A := A) ?_
  exact Subset.trans h ha

abbrev OuterMonotonicity := @lemma_7_2_5_vii

theorem chooseBoxCover {s : Set (Coordinates n)} {δ : ℝ≥0∞}
    (hs : outer s ≠ ∞) (hd : 0 < δ) :
    ∃ (J : Type), Countable J ∧ ∃ B : J → BoxData n,
      Covers B s ∧ (∑' j, cost (B j)) < outer s + δ := by
  have lt : sInf (coverPrices s) < outer s + δ := ENNReal.lt_add_right hs hd.ne'
  obtain ⟨_,⟨J,hJ,B,hB,rfl⟩,hl⟩ := sInf_lt_iff.mp lt
  exact ⟨J,hJ,B,hB,hl⟩

theorem p168_l07 {J : Type} (r : J → ℕ) (hr : Injective r) (ε : ℝ≥0∞) :
    (∑' j, ε * (2⁻¹ : ℝ≥0∞) ^ (r j + 1)) ≤ ε := by
  refine (ENNReal.tsum_comp_le_tsum_of_injective hr
    (fun i => ε * (2⁻¹ : ℝ≥0∞) ^ (i + 1))).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,
    inv_inv,ENNReal.inv_mul_cancel (by simp) (by simp),mul_one]

abbrev GeometricCoverBudget := @p168_l07

theorem lemma_7_2_5_x {J : Type} [Countable J] (A : J → Set (Coordinates n)) :
    outer (⋃ j, A j) ≤ ∑' j, outer (A j) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  obtain ⟨r,hr⟩ := exists_injective_nat J
  let δ (j : J) : ℝ≥0∞ := ε * (2⁻¹ : ℝ≥0∞) ^ (r j + 1)
  have hd (j) : 0 < δ j := by
    have he : 0 < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
    exact ENNReal.mul_pos_iff.mpr ⟨he,ENNReal.pow_pos (by simp) _⟩
  choose K hK B hB hcost using fun j =>
    chooseBoxCover (s := A j) (ENNReal.ne_top_of_tsum_ne_top hfin.ne j) (hd j)
  letI : ∀ j, Countable (K j) := hK
  let C (p : Σ j, K j) := B p.1 p.2
  have hc : Covers C (⋃ j, A j) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hB j hj)
    exact mem_iUnion.mpr ⟨⟨j,k⟩,hk⟩
  refine (outer_le_cost hc).trans ?_
  rw [ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum fun j => (hcost j).le).trans ?_
  rw [ENNReal.tsum_add]
  exact add_le_add le_rfl (p168_l07 r hr _)

abbrev OuterCountableSubadditivity := @lemma_7_2_5_x

theorem lemma_7_2_5_viii {J : Type} [Fintype J] (A : J → Set (Coordinates n)) :
    outer (⋃ j, A j) ≤ ∑ j, outer (A j) := by
  simpa [tsum_fintype] using lemma_7_2_5_x A

abbrev OuterFiniteSubadditivity := @lemma_7_2_5_viii

theorem outer_union (s t : Set (Coordinates n)) : outer (s ∪ t) ≤ outer s + outer t := by
  rw [union_eq_iUnion]
  simpa [Fintype.sum_bool] using lemma_7_2_5_viii (fun b : Bool => cond b s t)

theorem shiftOuter_le (x : Coordinates n) (s : Set (Coordinates n)) :
    outer (translate x s) ≤ outer s := by
  refine le_outer fun A h => ?_
  have sh : Covers (fun j => shiftBox x (A j)) (translate x s) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h hy)
    exact mem_iUnion.mpr ⟨j,by rw [shiftInside]; exact ⟨y,hj,rfl⟩⟩
  simpa only [cost,shiftVolume] using outer_le_cost sh

theorem lemma_7_2_5_xiii (x : Coordinates n) (s : Set (Coordinates n)) :
    outer (translate x s) = outer s := by
  refine le_antisymm (shiftOuter_le x s) ?_
  simpa only [translate,image_image,← add_assoc,neg_add_cancel,zero_add,image_id'] using shiftOuter_le (-x) (translate x s)

abbrev OuterTranslation := @lemma_7_2_5_xiii

theorem lemma_7_2_5 (n : ℕ) :
    p160_l22 (outer (n := n)) ∧ p160_l23 (fun _ => True) (outer (n := n)) ∧
    p160_l24 (fun _ => True) (outer (n := n)) ∧ p160_l26 (fun _ => True) (outer (n := n)) ∧
    p160_l37 (fun _ => True) (outer (n := n)) ∧ p160_l53 (fun _ => True) (outer (n := n)) :=
  ⟨lemma_7_2_5_v, fun s _ => lemma_7_2_5_vi s,fun _ _ _ _ h => lemma_7_2_5_vii h,
    fun A _ => lemma_7_2_5_viii A,fun A _ => lemma_7_2_5_x A,
    fun x s _ => ⟨trivial,lemma_7_2_5_xiii x s⟩⟩

abbrev OuterMeasureProperties := lemma_7_2_5
abbrev exercise_7_2_1 := lemma_7_2_5
abbrev PropertiesByBoxCovers := exercise_7_2_1

end

end Tao.Analysis2.Chapter07
