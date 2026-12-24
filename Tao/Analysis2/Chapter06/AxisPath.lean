import Tao.Analysis2.Chapter06.AxisMeanValue

/-! Theorem 6.3.8, PDF 138–139. A vertex of the coordinate
path has traversed the coordinates in a finite set. A point
on the next edge has moved through part of one more coordinate.
The Euclidean distance to the base is bounded by the length
of the full displacement. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E F : Set (RowVector n)} {x v : RowVector n}
variable {s : Finset (Fin n)} {j : Fin n} {t : ℝ}

def traversed (v : RowVector n) (s : Finset (Fin n)) := ∑ j ∈ s, v j • basisRow j

theorem traversedCoordinate (v : RowVector n) (s : Finset (Fin n)) (j : Fin n) :
    traversed v s j = if j ∈ s then v j else 0 := by
  rw [traversed,rowSumAt]
  simp [basisRowValue]

theorem traversedAll (v : RowVector n) : traversed v Finset.univ = v := (p127_l42 v).symm

theorem p138_l35 (x y : RowVector n) :
    y = x + ∑ j, (y-x) j • basisRow j ∧
    ‖y-x‖ = Real.sqrt (∑ j, (y-x) j ^ 2) ∧ ∀ j, |(y-x) j| ≤ ‖y-x‖ :=
  ⟨by rw [← p127_l42,add_sub_cancel],p133_l33 _,coordinateLeNorm _⟩

abbrev DisplacementCoordinates := @p138_l35

theorem intermediateCoordinate (hj : j ∉ s) (ht : t ∈ uIcc 0 (v j)) (k : Fin n) :
    |(traversed v s + t • basisRow j) k| ≤ |v k| := by
  by_cases h : k = j
  · subst k
    simp only [PiLp.add_apply,traversedCoordinate,if_neg hj,PiLp.smul_apply,smul_eq_mul,
      basisRowValue,if_true,mul_one,zero_add]
    rcases le_total 0 (v j) with hu|hu
    · rw [uIcc_of_le hu] at ht
      rw [abs_of_nonneg ht.1,abs_of_nonneg hu]
      exact ht.2
    · rw [uIcc_of_ge hu] at ht
      rw [abs_of_nonpos ht.2,abs_of_nonpos hu]
      exact neg_le_neg ht.1
  · simp only [PiLp.add_apply,traversedCoordinate,PiLp.smul_apply,smul_eq_mul,basisRowValue,
      if_neg h,mul_zero,add_zero]
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _

theorem intermediateNorm (hj : j ∉ s) (ht : t ∈ uIcc 0 (v j)) :
    ‖traversed v s + t • basisRow j‖ ≤ ‖v‖ := by
  rw [p133_l33,p133_l33]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro k _
  exact sq_le_sq.mpr (intermediateCoordinate hj ht k)

theorem intermediateBall {δ : ℝ} (hv : ‖v‖ < δ) (hj : j ∉ s) (ht : t ∈ uIcc 0 (v j)) :
    x + traversed v s + t • basisRow j ∈ Metric.ball x δ := by
  rw [Metric.mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
  exact (intermediateNorm hj ht).trans_lt hv

end

end Tao.Analysis2.Chapter06
