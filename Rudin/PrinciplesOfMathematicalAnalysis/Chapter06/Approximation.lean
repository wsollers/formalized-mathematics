import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.QuadraticNorm

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_interpolate (H : RSIntegrable f α a b) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g a = f a ∧ g b = f b ∧
      ∀ t ∈ Icc a b, g t ∈ Icc (CellInf f a b) (CellSup f a b) := by
  have h := H.1
  rcases h.eq_or_lt with e|l
  · subst b
    exact ⟨fun _ => f a,continuous_const,rfl,rfl,fun _ _ =>
      helper_extrema H.2.2.1 le_rfl le_rfl (left_mem_Icc.mpr le_rfl)⟩
  let w := fun t => (t-a)/(b-a)
  let g := fun t => (1-w t)*f a+w t*f b
  have T := sub_ne_zero.mpr l.ne'
  refine ⟨g,by unfold g w; fun_prop,by simp [g,w],by simp [g,w,T],fun t ht => ?_⟩
  have X : 0 ≤ w t := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr l.le)
  have Y : 0 ≤ 1-w t := sub_nonneg.mpr
    ((div_le_iff₀ (sub_pos.mpr l)).mpr (by linarith [ht.2]))
  obtain ⟨A,B⟩ := helper_extrema H.2.2.1 le_rfl le_rfl (left_mem_Icc.mpr l.le)
  obtain ⟨C,D⟩ := helper_extrema H.2.2.1 le_rfl le_rfl (right_mem_Icc.mpr l.le)
  unfold g
  exact ⟨by linarith [mul_le_mul_of_nonneg_left A Y,mul_le_mul_of_nonneg_left C X],
    by linarith [mul_le_mul_of_nonneg_left B Y,mul_le_mul_of_nonneg_left D X]⟩
noncomputable abbrev LinearInterpolationWithinCellBounds := @helper_interpolate

theorem helper_interpolation_error (H : RSIntegrable f α a b)
    (B : ∀ t ∈ Icc a b, |f t| ≤ M) (P : List ℝ) :
    ∃ u : ℝ → ℝ, Continuous u ∧ u a = f a ∧ u b = f b ∧
    ∀ g : ℝ → ℝ, Continuous g → EqOn g u (Icc a b) →
      RSIntegral (fun t => (f t-g t)^2) α a b ≤ 2*M*Gap f α a b P := by
  induction P generalizing a b with
  | nil =>
    obtain ⟨u,C,A,D,V⟩ := helper_interpolate H
    refine ⟨u,C,A,D,fun g G E => ?_⟩
    let d := CellSup f a b - CellInf f a b
    have R := helper_cell_bounds (f := f) H.1 (fun t ht => (abs_le.mp (B t ht)).1)
      (fun t ht => (abs_le.mp (B t ht)).2)
    have K := helper_square (helper_sub_integral H (theorem_6_8 H.1 H.2.1 G.continuousOn)).1
    have J := helper_constant H.1 H.2.1 (2*M*d)
    have X := theorem_6_12_b K J.1 (by
      intro t ht
      rw [E ht,← sq_abs]
      obtain ⟨L,U⟩ := helper_extrema H.2.2.1 le_rfl le_rfl ht
      have F : |f t-u t| ≤ d := by
        unfold d
        exact abs_le.mpr ⟨by linarith [(V t ht).2],by linarith [(V t ht).1]⟩
      have S : d ≤ 2*M := by unfold d; linarith [R.1,R.2.2]
      rw [sq]
      exact mul_le_mul (F.trans S) F (abs_nonneg _) ((abs_nonneg _).trans (F.trans S)))
    apply X.trans
    rw [J.2]
    unfold Gap helper_gap_size
    rw [helper_gap]
    change 2*M*d*(α b-α a) ≤ 2*M*(d*(α b-α a))
    exact (mul_assoc _ _ _).le
  | cons c P ih =>
    by_cases h : a < c ∧ c < b
    · obtain ⟨L,R,_⟩ := theorem_6_12_c H h.1.le h.2.le
      have S := Icc_subset_Icc (le_refl a) h.2.le
      have T := Icc_subset_Icc h.1.le (le_refl b)
      obtain ⟨u,C,A,D,U⟩ := ih L (fun t ht => B t (S ht))
      obtain ⟨v,F,E,J,V⟩ := ih R (fun t ht => B t (T ht))
      let w := fun t => if t ≤ c then u t else v t
      have K : Continuous w := C.if_le F continuous_id continuous_const (by
        intro x hx; change x = c at hx; rw [hx,D,E])
      refine ⟨w,K,by simp [w,h.1.le,A],by simp [w,h.2.not_ge,J],fun g G Q => ?_⟩
      have X := U g G (fun t ht => (Q (S ht)).trans (if_pos ht.2))
      have Y := V g G (by
        intro t ht
        rw [Q (T ht)]
        rcases ht.1.eq_or_lt with e|p
        · subst t; simp [w,D,E]
        exact if_neg p.not_ge)
      have Z := helper_square (helper_sub_integral H (theorem_6_8 H.1 H.2.1 G.continuousOn)).1
      rw [← (theorem_6_12_c Z h.1.le h.2.le).2.2]
      apply (add_le_add X Y).trans
      unfold Gap helper_gap_size
      rw [helper_gap,helper_gap,helper_gap,helper_cons,if_pos h,mul_add]
    have e : Gap f α a b (c::P) = Gap f α a b P := by
      unfold Gap helper_gap_size
      rw [helper_gap,helper_gap,helper_cons,if_neg h]
    rw [e]
    exact ih H B
noncomputable abbrev PiecewiseLinearQuadraticError := @helper_interpolation_error

theorem exercise_6_12 (H : RSIntegrable f α a b) (he : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ QuadraticSeminorm (fun t => f t-g t) α a b < ε := by
  obtain ⟨M,B⟩ := H.2.2.1
  have hM := (abs_nonneg _).trans (B a (left_mem_Icc.mpr H.1))
  obtain ⟨δ,hδ,K⟩ := helper_budget (2*M) (sq_pos_of_pos he)
  obtain ⟨P,T⟩ := helper_gap_small H hδ
  obtain ⟨u,C,_,_,E⟩ := helper_interpolation_error H B P
  refine ⟨u,C,Real.sqrt_lt' he |>.mpr ?_⟩
  apply (E u C (fun _ _ => rfl)).trans_lt
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right T.le (by positivity)).trans_lt K
noncomputable abbrev ContinuousApproximationInQuadraticSeminorm := @exercise_6_12

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
