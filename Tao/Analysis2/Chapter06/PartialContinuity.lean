import Tao.Analysis2.Chapter06.AxisPath

/-! Theorem 6.3.8, PDF 138–139. Choose the minimum of finitely
many continuity radii. Control a single coordinate step uniformly
inside that ball, then telescope along the coordinates. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E F : Set (RowVector n)} {x v : RowVector n} {ε δ : ℝ}
variable {f : RowVector n → RowVector m} {D : Fin n → RowVector n → RowVector m}

def p138_l03 (D : Fin n → RowVector n → RowVector m) (x v : RowVector n) :=
  ∑ j, v j • D j x

abbrev partialLinearization := @p138_l03

theorem partialLinearizationLinear (D : Fin n → RowVector n → RowVector m) (x : RowVector n) :
    LinearTransformation (partialLinearization D x) := by
  constructor
  · intro v w
    simp only [partialLinearization,p138_l03,PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  · intro v c
    simp only [partialLinearization,p138_l03,PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem p138_l25 (hx : x ∈ interior F) (hc : ∀ j, ContinuousWithinAt (D j) F x) (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball x δ ⊆ F ∧
      ∀ j y, y ∈ Metric.ball x δ → ‖D j y - D j x‖ ≤ ε / (n * (m:ℝ)) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have he : 0 < ε / (n * (m:ℝ)) := div_pos hε (mul_pos
    (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr (NeZero.pos m)))
  choose d hd hu using fun j => Metric.continuousWithinAt_iff.mp (hc j) _ he
  let a (j : Fin n) := min (r/2) (d j)
  let δ := Finset.univ.inf' Finset.univ_nonempty a
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr
    (fun j _ => lt_min (half_pos hr) (hd j))
  have hl (j) : δ ≤ a j := Finset.inf'_le _ (Finset.mem_univ j)
  have hs : Metric.ball x δ ⊆ F :=
    (Metric.ball_subset_ball (((hl 0).trans (min_le_left _ _)).trans (half_le_self hr.le))).trans hb
  refine ⟨δ,hδ,hs,fun j y hy => ?_⟩
  rw [← dist_eq_norm]
  exact (hu j (hs hy) ((Metric.mem_ball.mp hy).trans_le
    ((hl j).trans (min_le_right _ _)))).le

abbrev CommonPartialContinuityRadius := @p138_l25

theorem p139_l34 (hp : ∀ j y, y ∈ F → HasPartial E f y j (D j y)) (hε : 0 < ε)
    (hs : Metric.ball x δ ⊆ F)
    (hu : ∀ j y, y ∈ Metric.ball x δ → ‖D j y - D j x‖ ≤ ε / (n * (m:ℝ)))
    (hv : ‖v‖ < δ) {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) :
    ‖f (x+traversed v s+v j • basisRow j) - f (x+traversed v s) - v j • D j x‖ ≤
      ε * ‖v‖ / n := by
  have h (t : ℝ) (ht : t ∈ uIcc 0 (v j)) :
      x + traversed v s + t • basisRow j ∈ Metric.ball x δ :=
    intermediateBall hv hj ht
  exact (p139_l23 (D := D j) (j := j) (x := x) (v := v j) (y := x+traversed v s)
    (fun t ht => hp j _ (hs (h t ht))) (fun t ht => hu j _ (h t ht))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (coordinateLeNorm v j) hε.le)
        (Nat.cast_nonneg _))

abbrev UniformCoordinateStepBound := @p139_l34

theorem telescopeCoordinates (hp : ∀ j y, y ∈ F → HasPartial E f y j (D j y)) (hε : 0 < ε)
    (hs : Metric.ball x δ ⊆ F)
    (hu : ∀ j y, y ∈ Metric.ball x δ → ‖D j y - D j x‖ ≤ ε / (n * (m:ℝ)))
    (hv : ‖v‖ < δ) (s : Finset (Fin n)) :
    ‖f (x+traversed v s) - f x - ∑ j ∈ s, v j • D j x‖ ≤
      s.card * (ε * ‖v‖ / n) := by
  induction s using Finset.induction_on with
  | empty => simp [traversed]
  | @insert j s hj ih =>
    have he : traversed v (insert j s) = traversed v s + v j • basisRow j := by
      rw [traversed,Finset.sum_insert hj,add_comm]
      rfl
    rw [he,← add_assoc,Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_succ,
      add_mul,one_mul,add_comm ((s.card:ℝ) * _)]
    have heq : f (x + traversed v s + v j • basisRow j) - f x -
        (v j • D j x + ∑ k ∈ s, v k • D k x) =
        (f (x + traversed v s + v j • basisRow j) - f (x+traversed v s) - v j • D j x) +
        (f (x+traversed v s) - f x - ∑ k ∈ s, v k • D k x) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (p139_l34 hp hε hs hu hv hj) ih)

theorem p139_l45 (hp : ∀ j y, y ∈ F → HasPartial E f y j (D j y)) (hε : 0 < ε)
    (hs : Metric.ball x δ ⊆ F)
    (hu : ∀ j y, y ∈ Metric.ball x δ → ‖D j y - D j x‖ ≤ ε / (n * (m:ℝ)))
    (hv : ‖v‖ < δ) :
    ‖f (x+v) - f x - partialLinearization D x v‖ ≤ ε * ‖v‖ := by
  have h := telescopeCoordinates hp hε hs hu hv Finset.univ
  rw [traversedAll,Finset.card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))] at h
  exact h

abbrev TelescopingLinearError := @p139_l45

end

end Tao.Analysis2.Chapter06
