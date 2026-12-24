import Tao.Analysis2.Chapter06.PartialContinuity
import Tao.Analysis2.Chapter06.DirectionalCounterexample

/-! Theorem 6.3.8 (PDF 137–139). Apply the telescoping estimate
on the common ball, divide by the nonzero displacement and take
the limit. This also identifies the hypothesis that fails for
the cubic quotient in Exercise 6.3.3. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E F : Set (RowVector n)} {x v : RowVector n} {ε : ℝ}
variable {f L : RowVector n → RowVector m} {D : Fin n → RowVector n → RowVector m}

theorem p138_l18 (hx : x ∈ interior E) (hL : LinearTransformation L)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, y ≠ x →
      ‖f y - f x - L (y-x)‖ ≤ ε * ‖y-x‖) : HasTotalDerivative E f x L := by
  refine ⟨interior_subset hx,interiorAccumulation hx,hL,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := h (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy hb
  have hn : y ≠ x := hy.2
  rw [Real.dist_eq,sub_zero,relativeError,abs_of_nonneg (by positivity),sub_add_eq_sub_sub]
  exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).mpr
    (hu y hb hn)).trans_lt (half_lt_self hε)

abbrev LinearErrorSuffices := @p138_l18

theorem theorem_6_3_8 (hFE : F ⊆ E) (hx : x ∈ interior F)
    (hp : ∀ j y, y ∈ F → HasPartial E f y j (D j y))
    (hc : ∀ j, ContinuousWithinAt (D j) F x) :
    HasTotalDerivative E f x (partialLinearization D x) := by
  apply p138_l18 (interior_mono hFE hx) (partialLinearizationLinear D x)
  intro ε hε
  obtain ⟨δ,hδ,hs,hu⟩ := p138_l25 hx hc hε
  refine ⟨δ,hδ,fun y hy _ => ?_⟩
  rw [Metric.mem_ball,dist_eq_norm] at hy
  have he := p139_l45 hp hε hs hu hy
  rwa [add_sub_cancel] at he

abbrev ContinuousPartialsImplyTotal := @theorem_6_3_8

theorem p139_l59 (hFE : F ⊆ E) (hx : x ∈ interior F)
    (hp : ∀ j y, y ∈ F → HasPartial E f y j (D j y))
    (hc : ∀ j, ContinuousOn (D j) F) (v : RowVector n) :
    HasDirectional E f x v (∑ j, v j • D j x) :=
  lemma_6_3_5 (interior_mono hFE hx)
    (theorem_6_3_8 hFE hx hp (fun j => hc j x (interior_subset hx))) v

abbrev ContinuousPartialsDirectionalFormula := @p139_l59

theorem exercise_6_3_3_continuity :
    ¬∃ (F : Set (RowVector 2)) (D : Fin 2 → RowVector 2 → RowVector 1),
      0 ∈ interior F ∧ (∀ j y, y ∈ F → HasPartial univ cubicQuotient y j (D j y)) ∧
      (∀ j, ContinuousWithinAt (D j) F 0) := by
  rintro ⟨F,D,hx,hp,hc⟩
  exact exercise_6_3_3 ⟨_,theorem_6_3_8 (subset_univ _) hx hp hc⟩

abbrev CubicPartialsFailContinuityHypothesis := exercise_6_3_3_continuity

end

end Tao.Analysis2.Chapter06
