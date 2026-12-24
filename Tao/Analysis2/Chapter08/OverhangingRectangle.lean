import Tao.Analysis2.Chapter08.CoverSeries

/-! PDF 202, lines 39–74. The single open box (−2,2)²
covers the whole closed square [−1,1]², within the allowed
error budget of 13. Its area is 16 and its restricted iterated
integral is 4, so neither printed equality holds in general. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

theorem p202_l39_counterexample (rev : Bool) :
    squareSet 1 ⊆ inside (squareBox 2) ∧ cost (squareBox 2) = 16 ∧
    outer (squareSet 1) = 4 ∧
    iterated rev (spanSet 1) (indicatorValue (inside (squareBox 2))) = 4 := by
  have h (s : Bool) : spanSet 1 ⊆ openSide s (squareBox 2) := by
    intro x hx
    change x 0 ∈ Icc (-(↑(1:ℕ):ℝ)) ↑(1:ℕ) at hx
    change x 0 ∈ Ioo (-(↑(2:ℕ):ℝ)) ↑(2:ℕ)
    norm_num at hx ⊢
    constructor <;> linarith [hx.1,hx.2]
  have hh : outer (squareSet 1) = 4 := by
    rw [squareCost,spanCost]
    norm_num
  refine ⟨?_,?_,hh,?_⟩
  · intro p hp i
    have h₁ := hp.1 i
    have h₂ := hp.2 i
    change p i ∈ Ioo (-(↑(2:ℕ):ℝ)) ↑(2:ℕ)
    change -(↑(1:ℕ):ℝ) ≤ p i at h₁
    change p i ≤ (↑(1:ℕ):ℝ) at h₂
    norm_num at h₁ h₂ ⊢
    constructor <;> linarith
  · rw [cost,p161_l42]
    norm_num [squareBox]
  · rw [(p202_l39_corrected (spanMeasurable 1) rev _).2.1,
      inter_eq_self_of_subset_left (h rev),inter_eq_self_of_subset_left (h (!rev)),← squareCost,hh]

abbrev OverhangingRectangleCounterexample := p202_l39_counterexample

theorem p202_l60_counterexample (rev : Bool) :
    ∃ B : Unit → BoxData 2, Covers B (squareSet 1) ∧
      (∑' j, cost (B j)) < outer (squareSet 1) + 13 ∧
      iterated rev (spanSet 1) (multiplicity B) ≠ ∑' j, cost (B j) := by
  obtain ⟨hs,hc,ha,hi⟩ := p202_l39_counterexample rev
  let B : Unit → BoxData 2 := fun _ => squareBox 2
  refine ⟨B,fun _ hx => mem_iUnion.mpr ⟨(),hs hx⟩,?_,?_⟩
  · norm_num [B,tsum_fintype,hc,ha]
  rw [(p202_l60_corrected (spanMeasurable 1) rev B).2.1]
  norm_num [B,tsum_fintype,hc,hi]

abbrev OverhangingCoverCounterexample := p202_l60_counterexample

end

end Tao.Analysis2.Chapter08
