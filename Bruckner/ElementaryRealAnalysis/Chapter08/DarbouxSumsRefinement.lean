import Bruckner.ElementaryRealAnalysis.Chapter08.TaggedSums
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Choose

/-! §8.2.17. Refinement uses only the two finite prefixes. Consecutive
old nodes delimit blocks of new cells, whose widths telescope. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04

abbrev PartitionRefines (m : ℕ) (y : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, ∃ j ≤ m, y j = x i

variable {a b : ℝ} {n m : ℕ} {x y : ℕ → ℝ}

private theorem nodeInInterval (hp : IntervalPartition a b n x) {i : ℕ} (hi : i ≤ n) :
    x i ∈ Icc a b := by
  have hx : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hp.2.2.2
  rw [← hp.2.1, ← hp.2.2.1]
  exact ⟨hx.monotoneOn (Nat.zero_le n) hi (Nat.zero_le i), hx.monotoneOn hi (mem_Iic.mpr le_rfl) hi⟩

theorem commonRefinement (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y) :
    ∃ (r : ℕ) (z : ℕ → ℝ), IntervalPartition a b r z ∧
      PartitionRefines r z n x ∧ PartitionRefines r z m y := by
  classical
  let S := (Finset.range (n + 1)).image x ∪ (Finset.range (m + 1)).image y
  have hx (i : ℕ) (hi : i ≤ n) : x i ∈ S :=
    Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
  have hy (i : ℕ) (hi : i ≤ m) : y i ∈ S :=
    Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
  have hS (u : ℝ) (hu : u ∈ S) : u ∈ Icc a b := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      exact nodeInInterval hp (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      exact nodeInInterval hq (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have ha : a ∈ S := hp.2.1 ▸ hx 0 (Nat.zero_le n)
  have hb : b ∈ S := hp.2.2.1 ▸ hx n le_rfl
  let r := S.card - 1
  have hr : S.card = r + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)).symm
  let z (i : ℕ) := if hi : i ≤ r then S.orderEmbOfFin hr ⟨i, Nat.lt_succ_of_le hi⟩ else a
  have hz (i : ℕ) (hi : i ≤ r) :
      z i = S.orderEmbOfFin hr ⟨i, Nat.lt_succ_of_le hi⟩ := dif_pos hi
  have hzmem (i : ℕ) (hi : i ≤ r) : z i ∈ Icc a b := by
    rw [hz i hi]
    exact hS _ (S.orderEmbOfFin_mem hr _)
  have honto (u : ℝ) (hu : u ∈ S) : ∃ j ≤ r, z j = u := by
    have h : u ∈ Set.range (S.orderEmbOfFin hr) := by
      rw [Finset.range_orderEmbOfFin]
      exact hu
    obtain ⟨j, hj⟩ := h
    have hjr : j.val ≤ r := Nat.le_of_lt_succ j.isLt
    exact ⟨j.val, hjr, (hz _ hjr).trans hj⟩
  have hmono : StrictMonoOn z (Iic r) := by
    intro i hi j hj hij
    rw [hz i hi, hz j hj]
    apply (S.orderEmbOfFin hr).strictMono
    exact hij
  obtain ⟨i, hi, hia⟩ := honto a ha
  obtain ⟨j, hj, hjb⟩ := honto b hb
  have h₀ : z 0 = a := le_antisymm
    ((hmono.monotoneOn (Nat.zero_le r) hi (Nat.zero_le i)).trans_eq hia)
    (hzmem 0 (Nat.zero_le r)).1
  have hᵣ : z r = b := le_antisymm (hzmem r le_rfl).2
    (hjb.symm.trans_le (hmono.monotoneOn hj (mem_Iic.mpr le_rfl) hj))
  have hpos : 0 < r := by
    have hx' : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hp.2.2.2
    apply (hmono.lt_iff_lt (Nat.zero_le r) (mem_Iic.mpr le_rfl)).mp
    rw [h₀, hᵣ, ← hp.2.1, ← hp.2.2.1]
    exact hx' (Nat.zero_le n) (mem_Iic.mpr le_rfl) hp.1
  exact ⟨r, z, ⟨hpos, h₀, hᵣ, fun k hk => hmono hk.le (Nat.succ_le_of_lt hk)
    (Nat.lt_succ_self k)⟩, fun k hk => honto _ (hx k hk), fun k hk => honto _ (hy k hk)⟩

abbrev CommonPartitionRefinement := @commonRefinement

private theorem refinementBlocks (hp : IntervalPartition a b n x)
    (hq : IntervalPartition a b m y) (hr : PartitionRefines m y n x) :
    ∃ k : ℕ → ℕ, k 0 = 0 ∧ k n = m ∧ ∀ i < n, k i ≤ k (i + 1) ∧
      (∑ j ∈ Finset.Ico (k i) (k (i + 1)), (y (j + 1) - y j)) = x (i + 1) - x i ∧
      ∀ j ∈ Finset.Ico (k i) (k (i + 1)), j < m ∧
        Icc (y j) (y (j + 1)) ⊆ Icc (x i) (x (i + 1)) := by
  have hy : StrictMonoOn y (Iic m) := strictMonoOn_Iic_of_lt_succ hq.2.2.2
  choose! k hk he using hr
  refine ⟨k, hy.injOn (hk 0 (Nat.zero_le n)) (Nat.zero_le m) ?_,
    hy.injOn (hk n le_rfl) (mem_Iic.mpr le_rfl) ?_, ?_⟩
  · rw [he 0 (Nat.zero_le n), hp.2.1, hq.2.1]
  · rw [he n le_rfl, hp.2.2.1, hq.2.2.1]
  intro i hi
  have hi' : i + 1 ≤ n := Nat.succ_le_of_lt hi
  have hki : k i ≤ k (i + 1) := by
    apply (hy.le_iff_le (hk i hi.le) (hk _ hi')).mp
    rw [he i hi.le, he _ hi']
    exact (hp.2.2.2 i hi).le
  refine ⟨hki, ?_, ?_⟩
  · rw [Finset.sum_Ico_eq_sub _ hki, Finset.sum_range_sub y, Finset.sum_range_sub y,
      he _ hi', he i hi.le, sub_sub_sub_cancel_right]
  intro j hj
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
  have hjm := hu.trans_le (hk _ hi')
  refine ⟨hjm, Icc_subset_Icc ?_ ?_⟩
  · rw [← he i hi.le]
    exact hy.monotoneOn (hk i hi.le) hjm.le hl
  · rw [← he _ hi']
    exact hy.monotoneOn (Nat.succ_le_of_lt hjm) (hk _ hi') (Nat.succ_le_of_lt hu)

theorem refinedCellSubset (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y)
    (hr : PartitionRefines m y n x) {j : ℕ} (hj : j < m) :
    ∃ i < n, Icc (y j) (y (j + 1)) ⊆ Icc (x i) (x (i + 1)) := by
  obtain ⟨k, h₀, hn, hk⟩ := refinementBlocks hp hq hr
  by_contra h
  have hle (i : ℕ) (hi : i ≤ n) : k i ≤ j := by
    induction i with
    | zero => rw [h₀]; exact Nat.zero_le _
    | succ i ih =>
      have hi' := Nat.lt_of_succ_le hi
      exact le_of_not_gt fun hlt =>
        h ⟨i, hi', ((hk i hi').2.2 j (Finset.mem_Ico.mpr ⟨ih hi'.le, hlt⟩)).2⟩
  exact hj.not_ge (hn.symm.trans_le (hle n le_rfl))

abbrev RefinedCellLiesInAnOriginalCell := @refinedCellSubset

theorem weightedRefinementLe (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y)
    (hr : PartitionRefines m y n x) (u v : ℕ → ℝ)
    (h : ∀ i < n, ∀ j < m, Icc (y j) (y (j + 1)) ⊆ Icc (x i) (x (i + 1)) → u i ≤ v j) :
    ∑ i ∈ Finset.range n, (x (i + 1) - x i) * u i ≤
      ∑ j ∈ Finset.range m, (y (j + 1) - y j) * v j := by
  obtain ⟨k, h₀, hn, hk⟩ := refinementBlocks hp hq hr
  let F (i : ℕ) := ∑ j ∈ Finset.range (k i), (y (j + 1) - y j) * v j
  calc
    _ ≤ ∑ i ∈ Finset.range n, (F (i + 1) - F i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      obtain ⟨hki, hw, hs⟩ := hk i hi'
      unfold F
      rw [← hw, Finset.sum_mul, ← Finset.sum_Ico_eq_sub _ hki]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hjm, hsub⟩ := hs j hj
      exact mul_le_mul_of_nonneg_left (h i hi' j hjm hsub)
        (sub_nonneg.mpr (hq.2.2.2 j hjm).le)
    _ = _ := by rw [Finset.sum_range_sub F]; simp [F, hn, h₀]

abbrev CompareCellWeightsUnderRefinement := @weightedRefinementLe

end Bruckner.ElementaryRealAnalysis.Chapter08
