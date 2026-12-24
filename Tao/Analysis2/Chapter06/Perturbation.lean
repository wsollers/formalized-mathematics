import Tao.Analysis2.Chapter06.Contraction
import Tao.Analysis2.Chapter06.GradientPair

/-! Lemma 6.6.6 (PDF 147–148). The auxiliary map preserves
the open ball and also a smaller closed ball of radius 2‖y‖.
Use the latter for completeness, including the case y = 0. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Chapter01 Set Metric

variable {n : ℕ} [NeZero n] {g : RowVector n → RowVector n} {r : ℝ}
variable {y : RowVector n}

def halfPerturbation (g : RowVector n → RowVector n) (r : ℝ) :=
  ∀ x ∈ ball 0 r, ∀ z ∈ ball 0 r, ‖g x - g z‖ ≤ 1/2 * ‖x-z‖

theorem p148_l03 (h : halfPerturbation g r) :
    InjOn (fun x => x + g x) (ball 0 r) := by
  intro x hx z hz he
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  change x + g x = z + g z at he
  have hu : g x - g z = z - x := by rw [sub_eq_sub_iff_add_eq_add,add_comm (g x),he]
  have hv := h x hx z hz
  rw [hu,norm_sub_rev] at hv
  linarith

abbrev SmallPerturbationInjective := @p148_l03

theorem p148_l13 (h : halfPerturbation g r) (hg : g 0 = 0) (hy : y ∈ ball 0 (r/2)) :
    MapsTo (fun x => y - g x) (ball 0 r) (ball 0 r) := by
  intro x hx
  have hz : (0 : RowVector n) ∈ ball 0 r :=
    mem_ball_self (by linarith [dist_nonneg (x := y) (y := 0),mem_ball.mp hy])
  have hb := h x hx 0 hz
  simp only [mem_ball,dist_zero_right,hg,sub_zero] at hb hx hy ⊢
  exact (norm_sub_le _ _).trans_lt (by linarith)

abbrev AuxiliaryOpenBallMap := @p148_l13

theorem p148_l22 (h : halfPerturbation g r) (hg : g 0 = 0) (hy : y ∈ ball 0 (r/2)) :
    ∃ ε > 0, 0 ∈ closedBall (0 : RowVector n) (r-ε) ∧
      closedBall (0 : RowVector n) (r-ε) ⊆ ball 0 r ∧
      MapsTo (fun x => y - g x) (closedBall 0 (r-ε)) (closedBall 0 (r-ε)) := by
  rw [mem_ball,dist_zero_right] at hy
  have hz : (0 : RowVector n) ∈ closedBall 0 (2*‖y‖) := mem_closedBall_self (by positivity)
  have hs : closedBall (0 : RowVector n) (2*‖y‖) ⊆ ball 0 r :=
    closedBall_subset_ball (by linarith)
  refine ⟨r-2*‖y‖,by linarith,?_⟩
  rw [sub_sub_cancel]
  refine ⟨hz,hs,fun x hx => ?_⟩
  have hb := h x (hs hx) 0 (hs hz)
  simp only [mem_closedBall,dist_zero_right,hg,sub_zero] at hb hx ⊢
  exact (norm_sub_le _ _).trans (by linarith)

abbrev AuxiliaryClosedBallMap := @p148_l22

theorem p148_l24 (h : halfPerturbation g r) {A : Set (RowVector n)} (hs : A ⊆ ball 0 r)
    (hm : MapsTo (fun x => y - g x) A A) :
    ContractionConstant dist (hm.restrict _ _ _) (1/2) := by
  refine ⟨by norm_num,by norm_num,fun x z => ?_⟩
  change dist (y - g x.val) (y - g z.val) ≤ 1/2 * dist x.val z.val
  rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev]
  exact h _ (hs x.property) _ (hs z.property)

abbrev AuxiliaryHalfContraction := @p148_l24

theorem p148_l27 (h : halfPerturbation g r) (hg : g 0 = 0) (hy : y ∈ ball 0 (r/2)) :
    y ∈ (fun x => x + g x) '' ball 0 r := by
  obtain ⟨ε,_,hz,hs,hm⟩ := p148_l22 h hg hy
  let A : Set (RowVector n) := closedBall 0 (r-ε)
  haveI : CompleteSpace A := isClosed_closedBall.completeSpace_coe
  obtain ⟨x,hx,_⟩ := (theorem_6_6_4 (distLaws A) ⟨_,p148_l24 h hs hm⟩).2
    ⟨⟨0,hz⟩⟩ (completeBridge.mpr inferInstance)
  have he : y - g x.val = x.val := congrArg Subtype.val hx
  exact ⟨x.val,hs x.property,(eq_sub_iff_add_eq.mp he.symm)⟩

abbrev FixedPointSolvesPerturbation := @p148_l27

theorem lemma_6_6_6 (h : halfPerturbation g r) (hg : g 0 = 0) :
    InjOn (fun x => x + g x) (ball 0 r) ∧
      ball 0 (r/2) ⊆ (fun x => x + g x) '' ball 0 r :=
  ⟨p148_l03 h,fun _ hy => p148_l27 h hg hy⟩

abbrev SmallPerturbationOfIdentity := @lemma_6_6_6

end

end Tao.Analysis2.Chapter06
