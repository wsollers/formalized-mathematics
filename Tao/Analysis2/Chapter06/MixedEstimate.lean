import Tao.Analysis2.Chapter06.RectangularDifference

/-! Theorem 6.5.4 (PDF 145–146). Choose a common radius for
the two mixed partials. Apply the ordinary mean value theorem
in the transverse coordinate, then integrate the pointwise bound. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Tao.Analysis1.Chapter11

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {E : Set (RowVector n)} {f : RowVector n → RowVector m}
variable {D : Fin n → RowVector n → RowVector m}
variable {H : Fin n → Fin n → RowVector n → RowVector m}
variable {x : RowVector n} {δ ε : ℝ}

theorem p145_l37 (h : SecondPartialData E f D H) (hx : x ∈ E) (i j : Fin n)
    (hε : 0 < ε) :
    ∃ δ > 0, Metric.closedBall x (2*δ) ⊆ E ∧
      (∀ y ∈ Metric.closedBall x (2*δ), ‖H i j y - H i j x‖ ≤ ε) ∧
      (∀ y ∈ Metric.closedBall x (2*δ), ‖H j i y - H j i x‖ ≤ ε) := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.domain x hx
  obtain ⟨s,hs,hu⟩ := Metric.continuousWithinAt_iff.mp (h.secondContinuous i j x hx) ε hε
  obtain ⟨t,ht,hv⟩ := Metric.continuousWithinAt_iff.mp (h.secondContinuous j i x hx) ε hε
  let δ := min r (min s t) / 3
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : 2*δ < min r (min s t) := by unfold δ at *; linarith
  obtain ⟨hr',hm'⟩ := lt_min_iff.mp hm
  obtain ⟨hs',ht'⟩ := lt_min_iff.mp hm'
  have hE : Metric.closedBall x (2*δ) ⊆ E :=
    fun y hy => hb (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hr'))
  refine ⟨δ,hδ,hE,fun y hy => ?_,fun y hy => ?_⟩
  · rw [← dist_eq_norm]
    exact (hu (hE hy) ((Metric.mem_closedBall.mp hy).trans_lt hs')).le
  · rw [← dist_eq_norm]
    exact (hv (hE hy) ((Metric.mem_closedBall.mp hy).trans_lt ht')).le

abbrev MixedContinuityRadius := @p145_l37

theorem p145_l87 (h : SecondPartialData E f D H) (hδ : 0 < δ)
    (hs : Metric.closedBall x (2*δ) ⊆ E) (i j : Fin n) (k : Fin m)
    {s : ℝ} (ht : s ∈ Icc 0 δ) :
    ∃ t ∈ Icc 0 δ, firstPartialJump D x i j δ k s =
      δ * H i j (x+s • basisRow i+t • basisRow j) k := by
  have hu : ∀ t ∈ uIcc 0 δ, HasPartial E (D i) (x+s • basisRow i+t • basisRow j) j
      (H i j (x+s • basisRow i+t • basisRow j)) := by
    rw [uIcc_of_le hδ.le]
    exact fun t hy => h.second i j _ (hs (rectangleInside i j ht hy))
  obtain ⟨t,hm,he⟩ := p138_l55 (D := H i j) hu k
  rw [uIcc_of_le hδ.le] at hm
  exact ⟨t,hm,he.trans (mul_comm _ _)⟩

abbrev TransverseMeanValue := @p145_l87

theorem p146_l12 (h : SecondPartialData E f D H) (hδ : 0 < δ)
    (hs : Metric.closedBall x (2*δ) ⊆ E) (i j : Fin n) (k : Fin m)
    (hc : ∀ y ∈ Metric.closedBall x (2*δ), ‖H i j y - H i j x‖ ≤ ε)
    {s : ℝ} (ht : s ∈ Icc 0 δ) :
    |firstPartialJump D x i j δ k s - δ * H i j x k| ≤ ε*δ := by
  obtain ⟨t,hu,he⟩ := p145_l87 h hδ hs i j k ht
  have hv := (coordinateLeNorm _ k).trans (hc _ (rectangleInside i j ht hu))
  rw [PiLp.sub_apply] at hv
  rw [he,← mul_sub,abs_mul,abs_of_pos hδ,mul_comm]
  exact mul_le_mul_of_nonneg_right hv hδ.le

abbrev FirstPartialJumpBound := @p146_l12

theorem p146_l20 (h : SecondPartialData E f D H) (hδ : 0 < δ)
    (hs : Metric.closedBall x (2*δ) ⊆ E) (i j : Fin n) (k : Fin m)
    (hc : ∀ y ∈ Metric.closedBall x (2*δ), ‖H i j y - H i j x‖ ≤ ε) :
    |rectangularDifference f x i j δ k - δ^2 * H i j x k| ≤ ε*δ^2 := by
  have hu := (p145_l73 h hδ i j k hs).sub (RIcc hδ.le (δ * H i j x k))
  have hb := RIcc hδ.le (ε*δ)
  have ht := RIcc hδ.le (-(ε*δ))
  have hl := ht.mono hu (fun _ hs' => (abs_le.mp (p146_l12 h hδ hs i j k hc hs')).1)
  have hr := hu.mono hb (fun _ hs' => (abs_le.mp (p146_l12 h hδ hs i j k hc hs')).2)
  rw [abs_le]
  constructor <;> linarith

abbrev RectangularMixedEstimate := @p146_l20

end

end Tao.Analysis2.Chapter06
