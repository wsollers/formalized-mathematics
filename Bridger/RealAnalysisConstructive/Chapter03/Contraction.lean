import Bridger.RealAnalysisConstructive.Chapter03.Series

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Function
open scoped Topology

def contractsOn (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) :=
  c < 1 ∧ ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ c*|x-y|

theorem exercise_3_3_11_a {a : SeqR} {c : ℝ} (p : c < 1) (k : ∀ i, |a i-a (i+1)| < c^i) :
    CauchySeq a :=
  cauchySeq_of_le_geometric c 1 p fun i => by simpa [Real.dist_eq] using (k i).le

variable {f : ℝ → ℝ} {I : Set ℝ} {x y c : ℝ}
lemma orbitInside (m : Set.MapsTo f I I) (h : x ∈ I) (n : ℕ) : f^[n] x ∈ I := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact m ih

theorem exercise_3_3_11_b_corrected (p : 0 ≤ c) (u : contractsOn f I c)
    (m : Set.MapsTo f I I) (h : x ∈ I) :
    (∀ i, dist (f^[i] x) (f^[i+1] x) ≤ dist x (f x)*c^i) ∧
    CauchySeq (fun i => f^[i] x) := by
  have l (i : ℕ) : dist (f^[i] x) (f^[i+1] x) ≤ dist x (f x)*c^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply' f (i+1),iterate_succ_apply' f i,pow_succ,← mul_assoc]
      simp only [Real.dist_eq] at ih ⊢
      have k := u.2 _ (orbitInside m h i) _ (orbitInside m h (i+1))
      rw [iterate_succ_apply' f i] at k ih
      exact k.trans (by rw [mul_comm c]; exact mul_le_mul_of_nonneg_right ih p)
  exact ⟨l,cauchySeq_of_le_geometric c (dist x (f x)) u.1 l⟩

theorem exercise_3_3_11_c_corrected (p : 0 ≤ c) (u : contractsOn f I c)
    (m : Set.MapsTo f I I) (h : x ∈ I) (l : IsClosed I) :
    ∃ y ∈ I, Lim (fun i => f^[i] x) y ∧ f y = y := by
  obtain ⟨z,t⟩ := p120_l63.mp (exercise_3_3_11_b_corrected p u m h).2
  have k := l.mem_of_tendsto t (Eventually.of_forall (orbitInside m h))
  refine ⟨z,k,t,?_⟩
  have s : Lim (fun i => f^[i+1] x) (f z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have v := (tendsto_iff_dist_tendsto_zero.mp t).const_mul c
    rw [mul_zero] at v
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
      (fun i => dist_nonneg) (fun i => ?_)
    rw [iterate_succ_apply',Real.dist_eq,Real.dist_eq]
    exact u.2 _ (orbitInside m h i) _ k
  exact tendsto_nhds_unique s ((tendsto_add_atTop_iff_nat 1).mpr t)

theorem exercise_3_3_11_d_corrected (u : contractsOn f I c) (h : x ∈ I) (k : y ∈ I)
    (v : f x = x) (w : f y = y) : x = y := by
  by_contra q
  have l := u.2 _ h _ k
  rw [v,w] at l
  exact l.not_gt (mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr q)) u.1)

def exits (x : ℝ) : ℝ := if x ∈ Set.Icc (0:ℝ) 1 then 2 else x+1
theorem exercise_3_3_11_c_counterexample :
    contractsOn exits (Set.Icc 0 1) 0 ∧ ¬∃ x, exits x = x := by
  refine ⟨⟨zero_lt_one,fun x h y k => by simp [exits,h,k]⟩,?_⟩
  rintro ⟨x,h⟩
  unfold exits at h
  split at h
  · rename_i t; linarith [t.2]
  · linarith

theorem exercise_3_3_11_b_counterexample :
    contractsOn exits (Set.Icc 0 1) 0 ∧ ¬CauchySeq (fun n => exits^[n] 1) := by
  have k (n : ℕ) : exits^[n] 1 = (n:ℝ)+1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,exits,Nat.cast_succ]
      split
      · rename_i h; linarith [h.2,Nat.cast_nonneg (α := ℝ) n]
      · rfl
  refine ⟨exercise_3_3_11_c_counterexample.1,fun v => ?_⟩
  obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp v 1 one_pos
  have l := h (N+1) (by omega) N le_rfl
  rw [Real.dist_eq,k,k,Nat.cast_succ,abs_lt] at l
  linarith

theorem exercise_3_3_11_d_counterexample :
    ∃ g : ℝ → ℝ, contractsOn g (Set.Icc 0 1) 0 ∧ g 0 = 0 ∧ g 2 = 2 ∧ (0:ℝ) ≠ 2 := by
  refine ⟨fun x => if x ∈ Set.Icc (0:ℝ) 1 then 0 else x,
    ⟨zero_lt_one,fun x h y k => by simp [h,k]⟩,?_⟩
  norm_num

abbrev ContractionOnInterval := @contractsOn
abbrev SmallAdjacentGaps := @exercise_3_3_11_a
abbrev EscapingOrbit := @exercise_3_3_11_b_counterexample
abbrev InvariantOrbit := @exercise_3_3_11_b_corrected
abbrev NoFixedPoint := @exercise_3_3_11_c_counterexample
abbrev FixedPointLimit := @exercise_3_3_11_c_corrected
abbrev OutsideFixedPoint := @exercise_3_3_11_d_counterexample
abbrev UniqueInside := @exercise_3_3_11_d_corrected

end
end Bridger.RealAnalysisConstructive.Chapter03
