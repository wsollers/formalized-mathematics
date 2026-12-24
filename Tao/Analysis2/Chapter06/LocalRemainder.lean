import Tao.Analysis2.Chapter06.SegmentIntegral

/-! PDF 152, lines 11–13. Quantify the observation that the
constant can be made smaller by taking a smaller ball. The
contraction terminology of Definition 6.6.1 also requires the
remainder to map that ball into itself. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Metric

variable {n : ℕ} [NeZero n] {E : Set (RowVector n)} {r : ℝ}
variable {g : RowVector n → RowVector n} {A : RowVector n → RowVector n → RowVector n}

theorem p152_l12 (h : DerivativeField E g A) (hz : 0 ∈ E) (ha : A 0 = 0) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ r > 0, ball 0 r ⊆ E ∧ ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ‖g x-g y‖ ≤ ε*‖x-y‖ := by
  let c := 1/(2*ε)
  have hc : 0 < c := by unfold c; positivity
  let B := fun x v => c • A x v
  have ht : DerivativeField E (fun x => c • g x) B := by
    refine ⟨h.domain,fun x hx => ?_,fun v => (h.continuous v).const_smul c⟩
    have hu : x ∈ interior E := by rwa [h.domain.interior_eq]
    have hA := (h.derivative x hx).2.2.1
    have hl : LinearTransformation (B x) := by
      refine ⟨fun y z => ?_,fun y a => ?_⟩
      · simp only [B,hA.1,smul_add]
      · simp only [B,hA.2,smul_comm c a]
    exact totalOfFDeriv hu hl ((interiorFDeriv hu (h.derivative x hx)).const_smul c)
  obtain ⟨r,hr,hs,hb⟩ := p151_l17 ht hz (by funext v; simp [B,ha])
  refine ⟨r,hr,hs,fun x hx y hy => ?_⟩
  have hu := p152_l10 ht hs hb x hx y hy
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at hu
  apply (mul_le_mul_iff_right₀ hc).mp
  exact hu.trans (le_of_eq (by unfold c; field_simp))

abbrev ArbitrarilySmallRemainderConstant := @p152_l12

theorem p152_l13_remainder (h : halfPerturbation g r) (hg : g 0 = 0) (hr : 0 < r) :
    ∃ hm : MapsTo g (ball 0 r) (ball 0 r), StrictContraction dist (hm.restrict _ _ _) := by
  have hm : MapsTo g (ball 0 r) (ball 0 r) := by
    intro x hx
    have hb := h x hx 0 (mem_ball_self hr)
    simp only [hg,sub_zero,mem_ball,dist_zero_right] at hb hx ⊢
    linarith
  refine ⟨hm,1/2,by norm_num,by norm_num,fun x y => ?_⟩
  change dist (g x.val) (g y.val) ≤ 1/2 * dist x.val y.val
  rw [dist_eq_norm,dist_eq_norm]
  exact h _ x.property _ y.property

abbrev RemainderContractsBall := @p152_l13_remainder

end

end Tao.Analysis2.Chapter06
