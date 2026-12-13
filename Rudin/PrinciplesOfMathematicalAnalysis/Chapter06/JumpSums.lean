import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ExercisesZero

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

def exercise_6_3_jump (m t : ℝ) : ℝ := if t < 0 then 0 else if t = 0 then m else 1
noncomputable abbrev JumpWithAssignedValue := @exercise_6_3_jump

theorem helper_jump_mono (hm : m ∈ Icc (0:ℝ) 1) : Monotone (JumpWithAssignedValue m) := by
  intro x y h
  unfold JumpWithAssignedValue exercise_6_3_jump
  repeat' split
  all_goals first | linarith [hm.1,hm.2] | exact (by exfalso; apply (show x ≠ 0 by assumption); linarith)
noncomputable abbrev MonotonicityOfJump := @helper_jump_mono

theorem helper_flat_cells (P : List ℝ) (W : ℝ → ℝ → ℝ) (h : a ≤ b)
    (H : ∀ x y, a ≤ x → x ≤ y → y ≤ b → W x y = 0) : CellSum P W a b = 0 := by
  induction P generalizing a b with
  | nil => exact H a b le_rfl h le_rfl
  | cons t P ih =>
    rw [helper_cons]
    split
    next ht =>
      rw [ih ht.1.le (fun x y hx l hy => H x y hx l (hy.trans ht.2.le)),
        ih ht.2.le (fun x y hx l hy => H x y (ht.1.le.trans hx) l hy),zero_add]
    exact ih h H
noncomputable abbrev VanishingCellCosts := @helper_flat_cells

theorem helper_jump_left (P : List ℝ) (h : a < 0) :
    ∃ l ∈ Ico a 0, ∀ W : ℝ → ℝ → ℝ,
      CellSum P (fun x y => W x y*(JumpWithAssignedValue m y-JumpWithAssignedValue m x)) a 0 =
        W l 0*m := by
  induction P generalizing a with
  | nil =>
    exact ⟨a,⟨le_rfl,h⟩,fun W => by
      simp [CellSum,helper_sum,JumpWithAssignedValue,exercise_6_3_jump,h]⟩
  | cons t P ih =>
    by_cases H : a < t ∧ t < 0
    · obtain ⟨l,hl,E⟩ := ih H.2
      refine ⟨l,⟨H.1.le.trans hl.1,hl.2⟩,fun W => ?_⟩
      rw [helper_cons,if_pos H,E W,helper_flat_cells P _ H.1.le,zero_add]
      intro x y _ l hy
      simp [JumpWithAssignedValue,exercise_6_3_jump,hy.trans_lt H.2,(l.trans hy).trans_lt H.2]
    obtain ⟨l,hl,E⟩ := ih h
    exact ⟨l,hl,fun W => by rw [helper_cons,if_neg H,E]⟩
noncomputable abbrev LeftNeighborAtJump := @helper_jump_left

theorem helper_jump_right (P : List ℝ) (h : 0 < b) :
    ∃ r ∈ Ioc 0 b, ∀ W : ℝ → ℝ → ℝ,
      CellSum P (fun x y => W x y*(JumpWithAssignedValue m y-JumpWithAssignedValue m x)) 0 b =
        W 0 r*(1-m) := by
  induction P generalizing b with
  | nil =>
    exact ⟨b,⟨h,le_rfl⟩,fun W => by
      simp [CellSum,helper_sum,JumpWithAssignedValue,exercise_6_3_jump,h.not_gt,h.ne']⟩
  | cons t P ih =>
    by_cases H : 0 < t ∧ t < b
    · obtain ⟨r,hr,E⟩ := ih H.1
      refine ⟨r,⟨hr.1,hr.2.trans H.2.le⟩,fun W => ?_⟩
      rw [helper_cons,if_pos H,E W,helper_flat_cells P _ H.2.le,add_zero]
      intro x y hx l _
      have X := H.1.trans_le hx
      have Y := X.trans_le l
      simp [JumpWithAssignedValue,exercise_6_3_jump,X.not_gt,Y.not_gt,X.ne',Y.ne']
    obtain ⟨r,hr,E⟩ := ih h
    exact ⟨r,hr,fun W => by rw [helper_cons,if_neg H,E]⟩
noncomputable abbrev RightNeighborAtJump := @helper_jump_right

theorem exercise_6_3_gap (B : BoundedOnInterval f (-1) 1) (hm : m ∈ Icc (0:ℝ) 1)
    (H : RSIntegrable f (JumpWithAssignedValue m) (-1) 1) (he : 0 < ε) :
    ∃ l < (0:ℝ), ∃ r > (0:ℝ),
      (∀ t ∈ Icc l 0, |f t-f 0| * m < ε) ∧ (∀ t ∈ Icc 0 r, |f t-f 0| * (1-m) < ε) := by
  obtain ⟨P,K⟩ := helper_gap_small H he
  have G := theorem_6_7_a H.2.1 B (definition_6_3_common [0] P (-1) 1).2 K
  obtain ⟨l,hl,L⟩ := helper_jump_left (m := m) P (by norm_num : (-1:ℝ) < 0)
  obtain ⟨r,hr,R⟩ := helper_jump_right (m := m) P zero_lt_one
  rw [helper_gap,List.singleton_append,helper_cons,if_pos (by norm_num),L,R] at G
  have J (x y : ℝ) (hx : -1 ≤ x) (hy : y ≤ 1) (hz : 0 ∈ Icc x y) (t : ℝ) (ht : t ∈ Icc x y) :
      |f t-f 0| ≤ CellSup f x y-CellInf f x y := by
    obtain ⟨A,D⟩ := helper_extrema B hx hy hz
    obtain ⟨E,F⟩ := helper_extrema B hx hy ht
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have A := J l 0 hl.1 zero_le_one (right_mem_Icc.mpr hl.2.le)
  have D := J 0 r (by norm_num) hr.2 (left_mem_Icc.mpr hr.1.le)
  have X := (abs_nonneg _).trans (A 0 (right_mem_Icc.mpr hl.2.le))
  have Y := (abs_nonneg _).trans (D 0 (left_mem_Icc.mpr hr.1.le))
  refine ⟨l,hl.2,r,hr.1,fun t ht => ?_,fun t ht => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (A t ht) hm.1).trans_lt
      (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg Y (sub_nonneg.mpr hm.2))) G)
  exact (mul_le_mul_of_nonneg_right (D t ht) (sub_nonneg.mpr hm.2)).trans_lt
    (lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg X hm.1)) G)
noncomputable abbrev OneSidedOscillationAtJump := @exercise_6_3_gap

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
