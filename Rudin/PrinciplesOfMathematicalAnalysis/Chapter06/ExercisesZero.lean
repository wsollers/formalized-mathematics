import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Primitive

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_zero_samples (H : RSIntegrable f α a b)
    (Z : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ t ∈ Icc x y, f t = 0) :
    RSIntegral f α a b = 0 := by
  have A (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :
      CellInf f x y*(α y-α x) ≤ 0*(α y-α x) ∧ 0*(α y-α x) ≤ CellSup f x y*(α y-α x) := by
    rcases l.eq_or_lt with e|p
    · subst y; simp
    obtain ⟨t,ht,e⟩ := Z x y hx p hy
    obtain ⟨L,U⟩ := helper_extrema H.2.2.1 hx hy ht
    rw [e] at L U
    have P : 0 ≤ α y-α x := (definition_6_2_bounds H.2.1 hx p.le hy).2.1
    exact ⟨mul_le_mul_of_nonneg_right L P,mul_le_mul_of_nonneg_right U P⟩
  apply helper_eq_of_sums H
  intro P
  have T := helper_telescoping P α 0 a b
  rw [zero_mul] at T
  rw [← T]
  exact ⟨helper_compare P H.1 fun x y hx l hy => (A x y hx l hy).1,
    helper_compare P H.1 fun x y hx l hy => (A x y hx l hy).2⟩
noncomputable abbrev IntegralVanishesFromDenseZeros := @helper_zero_samples

theorem exercise_6_1 (hα : MonotoneOn α (Icc a b)) (hc : c ∈ Icc a b)
    (C : ContinuousWithinAt α (Icc a b) c) (E : f c = 1)
    (Z : ∀ t ∈ Icc a b, t ≠ c → f t = 0) :
    RSIntegrable f α a b ∧ RSIntegral f α a b = 0 := by
  have B : BoundedOnInterval f a b := by
    refine ⟨1,fun t ht => ?_⟩
    by_cases e : t = c
    · simp [e,E]
    simp [Z t ht e]
  have H : RSIntegrable f α a b := by
    apply theorem_6_10 (hc.1.trans hc.2) hα B {c}
    · intro t ht h
      have e : t ≠ c := by simpa using h
      apply (show ContinuousWithinAt (fun _ => (0:ℝ)) (Icc a b) t from continuousWithinAt_const).congr_of_eventuallyEq _ (Z t ht e)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds e)]
        with y hy he
      exact Z y hy he
    intro t _ h
    rw [Finset.mem_singleton.mp h]
    exact C
  refine ⟨H,helper_zero_samples H (fun x y hx l hy => ?_)⟩
  by_cases e : x = c
  · exact ⟨y,right_mem_Icc.mpr l.le,Z y ⟨hx.trans l.le,hy⟩ (e ▸ l.ne')⟩
  exact ⟨x,left_mem_Icc.mpr l.le,Z x ⟨hx,l.le.trans hy⟩ e⟩
noncomputable abbrev PointIndicatorAtContinuousIntegrator := @exercise_6_1

theorem helper_integral_nonneg (H : RSIntegrable f α a b)
    (B : ∀ t ∈ Icc a b, 0 ≤ f t) : 0 ≤ RSIntegral f α a b := by
  have Z := helper_constant H.1 H.2.1 0
  have A := theorem_6_12_b Z.1 H B
  rwa [Z.2,zero_mul] at A
noncomputable abbrev NonnegativeIntegral := @helper_integral_nonneg

theorem exercise_6_2 (hab : a < b) (C : ContinuousOn f (Icc a b))
    (B : ∀ t ∈ Icc a b, 0 ≤ f t) (E : RiemannIntegral f a b = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  have H := theorem_6_8 hab.le (monotone_id.monotoneOn _) C
  have Z : EqOn (IntegralPrimitive f a) (fun _ => 0) (Icc a b) := by
    intro t ht
    obtain ⟨L,U,T⟩ := theorem_6_12_c H ht.1 ht.2
    have l := helper_integral_nonneg L fun x hx => B x (Icc_subset_Icc le_rfl ht.2 hx)
    have u := helper_integral_nonneg U fun x hx => B x (Icc_subset_Icc ht.1 le_rfl hx)
    change RSIntegral f id a t = 0
    change RSIntegral f id a b = 0 at E
    linarith
  intro t ht
  have D := theorem_6_20_deriv H ht (C t ht)
  have K : HasDerivWithinAt (IntegralPrimitive f a) 0 (Icc a b) t :=
    (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr Z (Z ht)
  exact (D.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans (K.derivWithin (uniqueDiffOn_Icc hab t ht))
noncomputable abbrev NonnegativeContinuousZeroIntegral := @exercise_6_2

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
