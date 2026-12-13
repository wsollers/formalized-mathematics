import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.DarbouxBounds
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Refinement

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem theorem_6_4_difference (u v w : ℝ) (α : ℝ → ℝ) (x t y : ℝ) :
    u*(α t-α x)+v*(α y-α t)-w*(α y-α x) =
      (u-w)*(α t-α x)+(v-w)*(α y-α t) := by ring
noncomputable abbrev SplitCellDifference := @theorem_6_4_difference

theorem helper_weighted_refine (hα : MonotoneOn α (Icc a b))
    (H : ∀ x y u v, a ≤ x → x ≤ u → u ≤ v → v ≤ y → y ≤ b → W x y ≤ W u v) :
    IncreasesUnderSplitting (fun x y => W x y*(α y-α x)) a b := by
  intro x t y hx l r hy
  apply sub_nonneg.mp
  rw [theorem_6_4_difference]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (H x y x t hx le_rfl l.le r.le hy))
      (definition_6_2_bounds hα hx l.le (r.le.trans hy)).2.1)
    (mul_nonneg (sub_nonneg.mpr (H x y t y hx l.le r.le le_rfl hy))
      (definition_6_2_bounds hα (hx.trans l.le) r.le hy).2.1)
noncomputable abbrev SubdivisionForNestedCellBounds := @helper_weighted_refine

theorem helper_negative (P : List ℝ) (W : ℝ → ℝ → ℝ) (a b : ℝ) :
    CellSum P (fun x y => -W x y) a b = -CellSum P W a b := by
  simpa using helper_linear P W W (-1) 0 a b
noncomputable abbrev NegatingCellSums := @helper_negative

theorem theorem_6_4 (hα : MonotoneOn α (Icc a b)) (B : BoundedOnInterval f a b)
    (H : Refines a b Q P) :
    LowerSum f α P a b ≤ LowerSum f α Q a b ∧ UpperSum f α Q a b ≤ UpperSum f α P a b := by
  have R : ∀ t ∈ P, a < t → t < b → t ∈ Q := by
    intro t ht l r
    have A := H (show t ∈ PartitionVertices a b P from Or.inr (Or.inr ⟨ht,l,r⟩))
    exact ((A.resolve_left l.ne').resolve_left r.ne).1
  constructor
  · apply helper_refine _ R
    apply helper_weighted_refine (W := CellInf f) hα
    intro x y u v hx l h r hy
    apply le_csInf ((nonempty_Icc.mpr h).image f)
    exact forall_mem_image.mpr fun z hz => (helper_extrema B hx hy (Icc_subset_Icc l r hz)).1
  have T : IncreasesUnderSplitting (fun x y => -CellSup f x y*(α y-α x)) a b := by
    apply helper_weighted_refine (W := fun x y => -CellSup f x y) hα
    intro x y u v hx l h r hy
    apply neg_le_neg
    apply csSup_le ((nonempty_Icc.mpr h).image f)
    exact forall_mem_image.mpr fun z hz => (helper_extrema B hx hy (Icc_subset_Icc l r hz)).2
  have K := helper_refine T R
  simp only [neg_mul,helper_negative,neg_le_neg_iff] at K
  exact K
noncomputable abbrev DarbouxRefinementInequalities := @theorem_6_4

theorem definition_6_3_common (P Q : List ℝ) (a b : ℝ) :
    Refines a b (P++Q) P ∧ Refines a b (P++Q) Q := by
  unfold Refines definition_6_3
  rw [definition_6_3_union]
  exact ⟨subset_union_left,subset_union_right⟩
noncomputable abbrev AppendRefinesBoth := @definition_6_3_common

theorem theorem_6_5_cross (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (P Q : List ℝ) :
    LowerSum f α P a b ≤ UpperSum f α Q a b := by
  have R := definition_6_3_common P Q a b
  obtain ⟨K,H⟩ := B
  exact (theorem_6_4 hα ⟨K,H⟩ R.1).1.trans
    ((definition_6_2_sum_bounds (f := f) hab hα (fun t ht => abs_le.mp (H t ht)) (P++Q)).2.1.trans
      (theorem_6_4 hα ⟨K,H⟩ R.2).2)
noncomputable abbrev EveryLowerSumBelowEveryUpperSum := @theorem_6_5_cross

theorem theorem_6_5 (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) :
    LowerIntegral f α a b ≤ UpperIntegral f α a b := by
  obtain ⟨L,U⟩ := definition_6_2_exists hab hα B
  exact L.2 (forall_mem_range.mpr fun P => U.2
    (forall_mem_range.mpr (theorem_6_5_cross hab hα B P)))
noncomputable abbrev LowerIntegralBelowUpperIntegral := @theorem_6_5

theorem theorem_6_6_sandwich (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (P : List ℝ) :
    LowerSum f α P a b ≤ LowerIntegral f α a b ∧
    UpperIntegral f α a b ≤ UpperSum f α P a b := by
  obtain ⟨L,U⟩ := definition_6_2_exists hab hα B
  exact ⟨L.1 (mem_range_self P),U.1 (mem_range_self P)⟩
noncomputable abbrev DarbouxEndpointComparison := @theorem_6_6_sandwich

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
