import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.JumpSums

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_jump_formula (W : ℝ → ℝ → ℝ) (m : ℝ) (l : -1 < x) (p : x < 0)
    (q : 0 < y) (r : y < 1) :
    CellSum [0,x,y] (fun s t => W s t*(JumpWithAssignedValue m t-JumpWithAssignedValue m s))
      (-1) 1 = W x 0*m + W 0 y*(1-m) := by
  simp only [helper_cons,if_pos (show (-1:ℝ) < 0 ∧ (0:ℝ) < 1 by norm_num),
    if_pos (And.intro l p),if_pos (And.intro q r),
    if_neg (show ¬(-1 < y ∧ y < x) from fun h => (p.trans q).not_gt h.2),
    if_neg (show ¬(x < y ∧ y < 0) from fun h => q.not_gt h.2),
    if_neg (show ¬(0 < x ∧ x < 1) from fun h => p.not_gt h.1)]
  norm_num [CellSum,helper_sum,JumpWithAssignedValue,exercise_6_3_jump,p,q.not_gt,q.ne']
noncomputable abbrev ThreeCutJumpFormula := @helper_jump_formula

theorem helper_jump_iff (B : BoundedOnInterval f (-1) 1) (hm : m ∈ Icc (0:ℝ) 1) :
    RSIntegrable f (JumpWithAssignedValue m) (-1) 1 ↔
      (0 < m → ContinuousWithinAt f (Iic 0) 0) ∧ (m < 1 → ContinuousWithinAt f (Ici 0) 0) := by
  constructor
  · intro H
    constructor
    · intro h
      apply Metric.continuousWithinAt_iff.mpr
      intro ε he
      obtain ⟨l,hl,r,hr,L,_⟩ := exercise_6_3_gap B hm H (mul_pos he h)
      refine ⟨-l,neg_pos.mpr hl,fun t ht d => ?_⟩
      rw [Real.dist_eq,sub_zero,abs_lt] at d
      rw [Real.dist_eq]
      exact lt_of_mul_lt_mul_right (L t ⟨by linarith,ht⟩) h.le
    intro h
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨l,hl,r,hr,_,R⟩ := exercise_6_3_gap B hm H (mul_pos he (sub_pos.mpr h))
    refine ⟨r,hr,fun t ht d => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_lt] at d
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_right (R t ⟨ht,d.2.le⟩) (sub_nonneg.mpr h.le)
  rintro ⟨L,R⟩
  apply (helper_bracket (by norm_num : (-1:ℝ) ≤ 1) ((helper_jump_mono hm).monotoneOn _) B
    (f 0) ?_).1
  intro ε he
  obtain ⟨x,hx,p,A⟩ : ∃ x : ℝ, -1 < x ∧ x < 0 ∧
      (f 0-ε)*m ≤ CellInf f x 0*m ∧ CellSup f x 0*m ≤ (f 0+ε)*m := by
    rcases hm.1.eq_or_lt with e|h
    · exact ⟨-1/2,by norm_num,by norm_num,by simp [← e]⟩
    obtain ⟨δ,hδ,D⟩ := Metric.continuousWithinAt_iff.mp (L h) ε he
    obtain ⟨x,k,u⟩ := exists_between (max_lt (by norm_num : (-1:ℝ) < 0) (neg_neg_of_pos hδ))
    rw [max_lt_iff] at k
    refine ⟨x,k.1,u,helper_weighted_extrema u.le hm.1 (fun t ht => ?_)⟩
    have T := D ht.2 (by rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith [k.2,ht.1,ht.2])
    rw [Real.dist_eq,abs_lt] at T
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hm.1,mul_le_mul_of_nonneg_right (by linarith) hm.1⟩
  obtain ⟨y,q,hy,J⟩ : ∃ y : ℝ, 0 < y ∧ y < 1 ∧
      (f 0-ε)*(1-m) ≤ CellInf f 0 y*(1-m) ∧ CellSup f 0 y*(1-m) ≤ (f 0+ε)*(1-m) := by
    rcases hm.2.eq_or_lt with e|h
    · exact ⟨1/2,by norm_num,by norm_num,by simp [e]⟩
    obtain ⟨δ,hδ,D⟩ := Metric.continuousWithinAt_iff.mp (R h) ε he
    obtain ⟨y,u,k⟩ := exists_between (lt_min zero_lt_one hδ)
    rw [lt_min_iff] at k
    have h' := sub_nonneg.mpr hm.2
    refine ⟨y,u,k.1,helper_weighted_extrema u.le h' (fun t ht => ?_)⟩
    have T := D ht.1 (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact ht.2.trans_lt k.2)
    rw [Real.dist_eq,abs_lt] at T
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) h',mul_le_mul_of_nonneg_right (by linarith) h'⟩
  refine ⟨[0,x,y],?_⟩
  unfold UpperSum LowerSum definition_6_2_upper definition_6_2_lower
  rw [helper_jump_formula _ _ hx p q hy,helper_jump_formula _ _ hx p q hy]
  constructor <;> linarith [A.1,A.2,J.1,J.2]
noncomputable abbrev ContinuityOnTheSidesCarryingMass := @helper_jump_iff

theorem exercise_6_3_value (hm : m ∈ Icc (0:ℝ) 1)
    (H : RSIntegrable f (JumpWithAssignedValue m) (-1) 1) :
    RSIntegral f (JumpWithAssignedValue m) (-1) 1 = f 0 := by
  let β := JumpWithAssignedValue m
  have T (x y : ℝ) (hx : -1 ≤ x) (l : x ≤ y) (hy : y ≤ 1) :
      CellInf f x y*(β y-β x) ≤ f 0*(β y-β x) ∧
      f 0*(β y-β x) ≤ CellSup f x y*(β y-β x) := by
    by_cases e : β y = β x
    · simp [e]
    have z : 0 ∈ Icc x y := by
      constructor
      · by_contra! p
        have q := p.trans_le l
        exact e (by simp [β,JumpWithAssignedValue,exercise_6_3_jump,p.not_gt,q.not_gt,p.ne',q.ne'])
      by_contra! p
      exact e (by simp [β,JumpWithAssignedValue,exercise_6_3_jump,p,l.trans_lt p])
    have M := sub_nonneg.mpr (helper_jump_mono hm l)
    obtain ⟨U,V⟩ := helper_extrema H.2.2.1 hx hy z
    exact ⟨mul_le_mul_of_nonneg_right U M,mul_le_mul_of_nonneg_right V M⟩
  apply helper_eq_of_sums H
  intro P
  have E := helper_telescoping P β (f 0) (-1) 1
  rw [show β 1 = 1 by norm_num [β,JumpWithAssignedValue,exercise_6_3_jump],
    show β (-1) = 0 by norm_num [β,JumpWithAssignedValue,exercise_6_3_jump],sub_zero,mul_one] at E
  exact ⟨(helper_compare P H.1 fun x y hx l hy => (T x y hx l hy).1).trans_eq E,
    E.symm.trans_le (helper_compare P H.1 fun x y hx l hy => (T x y hx l hy).2)⟩
noncomputable abbrev JumpIntegralEqualsCentralValue := @exercise_6_3_value

theorem exercise_6_3 (B : BoundedOnInterval f (-1) 1) :
    (RSIntegrable f (JumpWithAssignedValue 0) (-1) 1 ↔ ContinuousWithinAt f (Ici 0) 0) ∧
    (RSIntegrable f (JumpWithAssignedValue 1) (-1) 1 ↔ ContinuousWithinAt f (Iic 0) 0) ∧
    (RSIntegrable f (JumpWithAssignedValue (1/2)) (-1) 1 ↔ ContinuousAt f 0) := by
  rw [helper_jump_iff B (by norm_num : (0:ℝ) ∈ Icc 0 1),
    helper_jump_iff B (by norm_num : (1:ℝ) ∈ Icc 0 1),
    helper_jump_iff B (by norm_num : (1/2:ℝ) ∈ Icc 0 1)]
  norm_num
  exact ⟨fun h => (continuousWithinAt_univ f 0).mp (by rw [← Iic_union_Ici (a := (0:ℝ))]; exact h.1.union h.2),
    fun h => ⟨h.continuousWithinAt,h.continuousWithinAt⟩⟩
noncomputable abbrev ThreeJumpContinuityCriteria := @exercise_6_3


theorem exercise_6_3_d (B : BoundedOnInterval f (-1) 1) (C : ContinuousAt f 0)
    (hm : m ∈ Icc (0:ℝ) 1) :
    RSIntegrable f (JumpWithAssignedValue m) (-1) 1 ∧
    RSIntegral f (JumpWithAssignedValue m) (-1) 1 = f 0 := by
  have H := (helper_jump_iff B hm).mpr ⟨fun _ => C.continuousWithinAt,fun _ => C.continuousWithinAt⟩
  exact ⟨H,exercise_6_3_value hm H⟩
noncomputable abbrev AllJumpConventionsAgreeAtContinuity := @exercise_6_3_d

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
