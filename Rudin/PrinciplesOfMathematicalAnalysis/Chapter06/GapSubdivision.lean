import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.MonotoneIntegrands

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_restrict (B : BoundedOnInterval f a b) (hx : a ≤ x) (hy : y ≤ b) :
    BoundedOnInterval f x y := by
  obtain ⟨K,H⟩ := B
  exact ⟨K,fun t ht => H t (Icc_subset_Icc hx hy ht)⟩
noncomputable abbrev RestrictBoundToSubinterval := @helper_restrict

def helper_gap_size (f α : ℝ → ℝ) (a b : ℝ) (P : List ℝ) :=
  UpperSum f α P a b - LowerSum f α P a b
noncomputable abbrev Gap := @helper_gap_size

theorem helper_gap_refine (hα : MonotoneOn α (Icc a b)) (B : BoundedOnInterval f a b)
    (R : Refines a b Q P) :
    Gap f α a b Q ≤ Gap f α a b P :=
  sub_le_sub (theorem_6_4 hα B R).2 (theorem_6_4 hα B R).1
noncomputable abbrev GapDecreases := @helper_gap_refine

theorem helper_gap_join (l : a ≤ c) (r : c ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (P Q : List ℝ) :
    ∃ R, Gap f α a b R ≤ Gap f α a c P + Gap f α c b Q := by
  rcases l.eq_or_lt with e|l
  · subst c
    exact ⟨Q,le_add_of_nonneg_left (sub_nonneg.mpr (theorem_6_5_cross le_rfl
      (hα.mono (Icc_subset_Icc le_rfl r)) (helper_restrict B le_rfl r) P P))⟩
  rcases r.eq_or_lt with e|r
  · subst c
    exact ⟨P,le_add_of_nonneg_right (sub_nonneg.mpr (theorem_6_5_cross le_rfl
      (hα.mono (Icc_subset_Icc l.le le_rfl)) (helper_restrict B l.le le_rfl) Q Q))⟩
  refine ⟨c::(P++Q),?_⟩
  have A := helper_gap_refine (hα.mono (Icc_subset_Icc le_rfl r.le))
    (helper_restrict B le_rfl r.le) (definition_6_3_common P Q a c).1
  have D := helper_gap_refine (hα.mono (Icc_subset_Icc l.le le_rfl))
    (helper_restrict B l.le le_rfl) (definition_6_3_common P Q c b).2
  apply le_trans _ (add_le_add A D)
  unfold Gap helper_gap_size UpperSum definition_6_2_upper LowerSum definition_6_2_lower
  rw [helper_cons,helper_cons,if_pos ⟨l,r⟩,if_pos ⟨l,r⟩]
  exact le_of_eq (by ring)
noncomputable abbrev CombiningDarbouxGaps := @helper_gap_join

theorem helper_gap_small (H : RSIntegrable f α a b) (he : 0 < ε) :
    ∃ P, Gap f α a b P < ε :=
  (theorem_6_6 H.1 H.2.1 H.2.2.1).mp H ε he
noncomputable abbrev SmallGapPartition := @helper_gap_small

theorem helper_short (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : ∀ t ∈ Icc a b, |f t| ≤ M) :
    Gap f α a b [] ≤ (α b-α a)*(2*M) := by
  obtain ⟨l,_,u⟩ := definition_6_2_sum_bounds (f := f) hab hα
    (fun t ht => abs_le.mp (B t ht)) []
  unfold Gap helper_gap_size
  linarith
noncomputable abbrev ExceptionalIntervalGapBound := @helper_short

theorem helper_near (hc : c ∈ Icc a b) (h : ContinuousWithinAt α (Icc a b) c)
    (he : 0 < ε) :
    ∃ l r, a ≤ l ∧ l ≤ c ∧ c ≤ r ∧ r ≤ b ∧ (l = a ∨ l < c) ∧ (r = b ∨ c < r) ∧
      α r-α l < ε := by
  obtain ⟨δ,hδ,D⟩ := Metric.continuousWithinAt_iff.mp h (ε/2) (half_pos he)
  let l := max a (c-δ/2)
  let r := min b (c+δ/2)
  have A : a ≤ l := le_max_left _ _
  have B : r ≤ b := min_le_left _ _
  have L : l ≤ c := max_le hc.1 (by linarith)
  have R : c ≤ r := le_min hc.2 (by linarith)
  have hl : c-δ/2 ≤ l := le_max_right _ _
  have hr : r ≤ c+δ/2 := min_le_right _ _
  refine ⟨l,r,A,L,R,B,?_,?_,?_⟩
  · rcases hc.1.eq_or_lt with e|e
    · exact Or.inl (le_antisymm (L.trans_eq e.symm) A)
    exact Or.inr (max_lt e (by linarith))
  · rcases hc.2.eq_or_lt with e|e
    · exact Or.inl (le_antisymm B (e.symm.trans_le R))
    exact Or.inr (lt_min e (by linarith))
  have X := D ⟨A,L.trans hc.2⟩ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have Y := D ⟨hc.1.trans R,B⟩ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at X Y
  linarith
noncomputable abbrev SmallIntegratorNeighborhood := @helper_near

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
