import Tao.Analysis2.Chapter07.MeasureGoal

/-! Section 7.1, PDF 160. Assign each point to the first set
containing it, in a numbering of the family. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ} {H : Set (Coordinates n) → Prop} {m : Set (Coordinates n) → ℝ≥0∞}

theorem disjointPieces (hc : p160_l04 H) (hb : p160_l05 H)
    {J : Type} [Countable J] (A : J → Set (Coordinates n)) (hA : ∀ j, H (A j))
    (hu : ∀ j : J, ∀ r : J → ℕ, H (⋃ i : {i // r i < r j}, A i)) :
    ∃ B : J → Set (Coordinates n), (∀ j, H (B j)) ∧ (∀ j, B j ⊆ A j) ∧
      Pairwise (Disjoint on B) ∧ (⋃ j, B j) = ⋃ j, A j := by
  classical
  obtain ⟨r,hr⟩ := exists_injective_nat J
  let B (j : J) := A j \ ⋃ i : {i // r i < r j}, A i
  refine ⟨B,fun j => differenceClosed hc hb (hA j) (hu j r),fun _ => sdiff_subset,?_,?_⟩
  · intro i j h
    refine disjoint_left.mpr fun x hi hj => ?_
    rcases lt_or_gt_of_ne (hr.ne h) with hlt|hgt
    · exact hj.2 (mem_iUnion.mpr ⟨⟨i,hlt⟩,hi.1⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨⟨j,hgt⟩,hj.1⟩)
  · refine Subset.antisymm (iUnion_mono fun _ => sdiff_subset) ?_
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hex : ∃ k, ∃ i : J, r i = k ∧ x ∈ A i := ⟨r j,j,rfl,hj⟩
    obtain ⟨i,hi,hx⟩ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨i,hx,?_⟩
    intro ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    exact (Nat.find_min hex (hi ▸ k.property : r k.val < Nat.find hex)) ⟨k.val,rfl,hk⟩

theorem p160_l58_finite (hc : p160_l04 H) (hb : p160_l05 H) (ha : p160_l33 H m) :
    p160_l26 H m := by
  intro J inst A hA
  obtain ⟨B,hB,hsub,hd,he⟩ := disjointPieces hc hb A hA fun j r =>
    (hb (fun i : {i // r i < r j} => A i) fun _ => hA _).1
  rw [← he,ha B hB hd]
  exact Finset.sum_le_sum fun i _ => p160_l56 hc hb ha _ _ (hB i) (hA i) (hsub i)

abbrev FiniteSubadditivityFromAdditivity := @p160_l58_finite

theorem p160_l58 (hc : p160_l04 H) (hs : p160_l10 H) (ha : p160_l44 H m) :
    p160_l37 H m := by
  intro J inst A hA
  have hb : p160_l05 H := p160_l15 hs
  obtain ⟨B,hB,hsub,hd,he⟩ := disjointPieces hc hb A hA fun j r =>
    (hs (fun i : {i // r i < r j} => A i) fun _ => hA _).1
  rw [← he,ha B hB hd]
  exact ENNReal.tsum_le_tsum fun i =>
    p160_l56 hc hb (p160_l55 ha) _ _ (hB i) (hA i) (hsub i)

abbrev CountableSubadditivityFromAdditivity := @p160_l58

end

end Tao.Analysis2.Chapter07
