import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.FiniteExceptions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_range_bounds (B : BoundedOnInterval f a b) :
    ∃ K : ℝ, MapsTo f (Icc a b) (Icc (-K) K) := by
  obtain ⟨K,H⟩ := B
  exact ⟨K,fun t ht => abs_le.mp (H t ht)⟩
noncomputable abbrev SymmetricRangeBound := @helper_range_bounds

theorem theorem_6_11 (H : RSIntegrable f α a b)
    (R : MapsTo f (Icc a b) (Icc m M)) (C : ContinuousOn g (Icc m M)) :
    RSIntegrable (g ∘ f) α a b := by
  obtain ⟨K,L⟩ := helper_compact_bound C
  have B : BoundedOnInterval (g ∘ f) a b := ⟨K,fun t ht => L _ (R ht)⟩
  have hK := (abs_nonneg _).trans (L _ (R (left_mem_Icc.mpr H.1)))
  apply (theorem_6_6 H.1 H.2.1 B).mpr
  intro ε he
  obtain ⟨η,hη,U⟩ := helper_budget (α b-α a) (half_pos he)
  obtain ⟨δ,hδ,D⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous C) η hη
  let k := 2*K/δ
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨θ,hθ,T⟩ := helper_budget k (half_pos he)
  obtain ⟨P,J⟩ := helper_gap_small H hθ
  have G : Gap (g ∘ f) α a b P ≤ η*(α b-α a)+k*Gap f α a b P := by
    unfold Gap helper_gap_size
    rw [helper_gap,helper_gap,← helper_telescoping P α η]
    have E := helper_linear P (fun x y => η*(α y-α x))
      (fun x y => (CellSup f x y-CellInf f x y)*(α y-α x)) 1 k a b
    rw [one_mul] at E
    rw [← E]
    apply helper_compare P H.1
    intro x y hx l hy
    rw [one_mul,← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (definition_6_2_bounds H.2.1 hx l hy).2.1
    apply helper_oscillation B hx l hy
    intro u hu v hv
    have Ru := R (Icc_subset_Icc hx hy hu)
    have Rv := R (Icc_subset_Icc hx hy hv)
    obtain ⟨lu,uu⟩ := helper_extrema H.2.2.1 hx hy hu
    obtain ⟨lv,uv⟩ := helper_extrema H.2.2.1 hx hy hv
    simp only [Function.comp_apply]
    rcases lt_or_ge (CellSup f x y-CellInf f x y) δ with small|large
    · have A := D _ Ru _ Rv (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq,abs_lt] at A
      exact A.2.le.trans (le_add_of_nonneg_right (mul_nonneg hk (sub_nonneg.mpr (lu.trans uu))))
    have E' : k*δ = 2*K := div_mul_cancel₀ _ hδ.ne'
    linarith [(abs_le.mp (L _ Ru)).2,(abs_le.mp (L _ Rv)).1,mul_le_mul_of_nonneg_left large hk]
  exact ⟨P,show Gap (g ∘ f) α a b P < ε by linarith [mul_le_mul_of_nonneg_left J.le hk]⟩
noncomputable abbrev ContinuousTransformOfIntegrableFunction := @theorem_6_11

theorem helper_continuous_transform (H : RSIntegrable f α a b) (C : Continuous g) :
    RSIntegrable (g ∘ f) α a b := by
  obtain ⟨_,R⟩ := helper_range_bounds H.2.2.1
  exact theorem_6_11 H R C.continuousOn
noncomputable abbrev GloballyContinuousTransform := @helper_continuous_transform

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
