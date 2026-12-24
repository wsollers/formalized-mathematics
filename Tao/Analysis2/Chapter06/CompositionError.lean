import Tao.Analysis2.Chapter06.BoundaryDerivatives

/-! Theorem 6.4.1 and Exercises 6.4.2–3, PDF 142–144.
Control each linear transformation using Exercise 6.1.4.
The relative error times the displacement recovers the remainder
even when an intermediate value equals the base value. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
variable {E : Set (RowVector n)} {x y : RowVector n}
variable {f L : RowVector n → RowVector m} {g K : RowVector m → RowVector p}
variable {A B : ℝ}

theorem absoluteRemainder (hL : LinearTransformation L) (f : RowVector n → RowVector m)
    (x y : RowVector n) :
    ‖f y - f x - L (y-x)‖ = relativeError f L x y * ‖y-x‖ := by
  by_cases h : y = x
  · subst y
    have he : L 0 = 0 := map_zero (asLinearMap hL)
    simp [he]
  · rw [relativeError,sub_add_eq_sub_sub,div_mul_cancel₀ _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

theorem p142_l20 (hL : LinearTransformation L) (hA : ∀ v, ‖L v‖ ≤ A * ‖v‖)
    (f : RowVector n → RowVector m) (x y : RowVector n) :
    ‖f y - f x‖ ≤ (relativeError f L x y + A) * ‖y-x‖ := by
  rw [add_mul,← absoluteRemainder hL]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (hA _))

abbrev LinearApproximationDisplacement := @p142_l20

theorem interiorError (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L) :
    Tendsto (relativeError f L x) (𝓝 x) (𝓝 0) := by
  have ht := hd.2.2.2
  rw [puncturedInterior hx] at ht
  rw [← pure_sup_nhdsNE,tendsto_sup]
  exact ⟨by rw [Tendsto,Filter.map_pure,relativeErrorAtBase]; exact pure_le_nhds _,ht⟩

theorem exercise_6_4_2 (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L) :
    ContinuousAt f x := by
  obtain ⟨A,_,hA⟩ := exercise_6_1_4_bound hd.2.2.1
  have ht : Tendsto (fun y => ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub (continuous_const (y := x))).norm.tendsto x
  have hu := ((interiorError hx hd).add_const A).mul ht
  rw [mul_zero] at hu
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) (p142_l20 hd.2.2.1 hA f x)

abbrev DifferentiableImpliesContinuous := @exercise_6_4_2

theorem p142_l25 (hK : LinearTransformation K) (f L : RowVector n → RowVector m)
    (g : RowVector m → RowVector p) (x y : RowVector n) :
    (g ∘ f) y - (g ∘ f) x - (K ∘ L) (y-x) =
      (g (f y) - g (f x) - K (f y - f x)) + K (f y - f x - L (y-x)) := by
  have he : K (f y - f x - L (y-x)) = K (f y - f x) - K (L (y-x)) :=
    map_sub (asLinearMap hK) _ _
  rw [he,Function.comp_apply,Function.comp_apply,Function.comp_apply]
  abel

abbrev ComposedRemainderIdentity := @p142_l25

theorem compositionErrorBound (hL : LinearTransformation L) (hK : LinearTransformation K)
    (hA : ∀ v, ‖L v‖ ≤ A * ‖v‖) (hB : ∀ w, ‖K w‖ ≤ B * ‖w‖)
    (f : RowVector n → RowVector m) (g : RowVector m → RowVector p)
    (x y : RowVector n) (hne : y ≠ x) :
    relativeError (g ∘ f) (K ∘ L) x y ≤
      relativeError g K (f x) (f y) * (relativeError f L x y + A) + B * relativeError f L x y := by
  have hn : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [← mul_le_mul_iff_left₀ hn,← absoluteRemainder (exercise_6_1_2 hK hL),
    p142_l25 hK,add_mul,mul_assoc,mul_assoc B,← absoluteRemainder hL]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ (hB _)
  rw [absoluteRemainder hK]
  exact mul_le_mul_of_nonneg_left (p142_l20 hL hA f x y) (by unfold relativeError; positivity)

end

end Tao.Analysis2.Chapter06
