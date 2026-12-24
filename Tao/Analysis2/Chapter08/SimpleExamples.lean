import Tao.Analysis2.Chapter08.DisjointIntegral
import Tao.Analysis2.Chapter07.Transversal

/-! Example 8.1.7. The domains here are the entire line. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)}

theorem integralCharacteristic (hE : Lebesgue E) (hs : E ⊆ Ω) :
    simpleIntegral Ω (characteristic E) = outer E := by
  let P : Pieces Ω Unit := ⟨fun _ => E,fun _ => hE,fun _ => hs,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have h : EqOn (characteristic E) (P.sum (fun _ => 1)) Ω := by
    intro x _
    simp [Pieces.sum,P]
  simpa [P] using integralOnPieces P (fun _ => 1) h

def twoSteps (x : Coordinates 1) : ℝ :=
  if x 0 ∈ Icc (1:ℝ) 2 then 3 else if x 0 ∈ Ioo (2:ℝ) 4 then 4 else 0

theorem example_8_1_7 : simpleIntegral univ twoSteps = 11 := by
  let A := onLine (Icc (1:ℝ) 2)
  let B := onLine (Ioo (2:ℝ) 4)
  have ha : Lebesgue A := lemma_7_4_11 _ (.inr (isClosed_Icc.preimage (continuous_apply 0)))
  have hb : Lebesgue B := lemma_7_4_11 _ (.inl (isOpen_Ioo.preimage (continuous_apply 0)))
  have hd : Disjoint A B := disjoint_left.mpr fun x hx hy => hx.2.not_gt hy.1
  let P : Pieces univ Bool := ⟨fun b => cond b A B,
    fun b => Bool.casesOn b hb ha,fun _ => subset_univ _,pairwise_on_bool.mpr hd⟩
  let c (b : Bool) : ℝ := cond b 3 4
  have h : EqOn twoSteps (P.sum c) univ := by
    intro x _
    by_cases hx : x 0 ∈ Icc (1:ℝ) 2
    · exact (if_pos hx).trans (P.sumOnPiece c (i := true) hx).symm
    rw [twoSteps,if_neg hx]
    by_cases hy : x 0 ∈ Ioo (2:ℝ) 4
    · exact (if_pos hy).trans (P.sumOnPiece c (i := false) hy).symm
    rw [if_neg hy]
    exact (P.sumOutside c (x := x) (fun i => Bool.casesOn i hy hx)).symm
  have ra : outer A = 1 := by
    simpa [A,outerLine,show (2:ℝ)-1=1 by norm_num] using closedIntervalCost (a := 1) (b := 2) (by norm_num)
  have rb : outer B = 2 := by
    have h' := intervalCost (a := 2) (b := 4) (by norm_num)
    norm_num [outerLine] at h'
    exact h'
  rw [integralOnPieces P c h,Fintype.sum_bool]
  change ENNReal.ofReal 3 * outer A + ENNReal.ofReal 4 * outer B = 11
  rw [ra,rb]
  norm_num

abbrev TwoStepIntegral := example_8_1_7

theorem p181_l50 : simpleIntegral univ (characteristic (onLine (Ici 0))) = ∞ := by
  have h : Lebesgue (onLine (Ici 0)) :=
    lemma_7_4_11 _ (.inr (isClosed_Ici.preimage (continuous_apply 0)))
  rw [integralCharacteristic h (subset_univ _)]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hs : onLine (Icc 0 (r:ℝ)) ⊆ onLine (Ici 0) := preimage_mono Icc_subset_Ici_self
  have he := closedIntervalCost (a := (0:ℝ)) (b := (r:ℝ)) r.property
  have le := lemma_7_2_5_vii hs
  change outerLine (Icc 0 (r:ℝ)) ≤ _ at le
  rw [he,sub_zero,ENNReal.ofReal_coe_nnreal] at le
  exact le

abbrev HalfLineInfiniteIntegral := p181_l50

end

end Tao.Analysis2.Chapter08
