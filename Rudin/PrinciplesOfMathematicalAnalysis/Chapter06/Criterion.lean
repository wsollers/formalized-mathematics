import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.DarbouxOrder

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem theorem_6_6_approx (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (he : 0 < ε) :
    ∃ P, UpperSum f α P a b < UpperIntegral f α a b + ε ∧
      LowerIntegral f α a b - ε < LowerSum f α P a b := by
  obtain ⟨L,U⟩ := definition_6_2_exists hab hα B
  obtain ⟨P,hP⟩ : ∃ P, UpperSum f α P a b < UpperIntegral f α a b + ε := by
    by_contra! h
    exact (not_le.mpr (lt_add_of_pos_right _ he)) (U.2 (forall_mem_range.mpr h))
  obtain ⟨Q,hQ⟩ : ∃ Q, LowerIntegral f α a b - ε < LowerSum f α Q a b := by
    by_contra! h
    exact (not_le.mpr (sub_lt_self _ he)) (L.2 (forall_mem_range.mpr h))
  have R := definition_6_3_common P Q a b
  exact ⟨P++Q,lt_of_le_of_lt (theorem_6_4 hα B R.1).2 hP,
    lt_of_lt_of_le hQ (theorem_6_4 hα B R.2).1⟩
noncomputable abbrev ApproximateBothExtrema := @theorem_6_6_approx

theorem theorem_6_6 (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) :
    RSIntegrable f α a b ↔ ∀ ε > 0, ∃ P, UpperSum f α P a b - LowerSum f α P a b < ε := by
  constructor
  · intro h ε he
    obtain ⟨P,u,l⟩ := theorem_6_6_approx hab hα B (half_pos he)
    exact ⟨P,by linarith [h.2.2.2]⟩
  intro h
  refine ⟨hab,hα,B,le_antisymm (theorem_6_5 hab hα B) ?_⟩
  by_contra! hlt
  obtain ⟨P,H⟩ := h _ (sub_pos.mpr hlt)
  obtain ⟨l,u⟩ := theorem_6_6_sandwich hab hα B P
  linarith
noncomputable abbrev DarbouxGapCriterion := @theorem_6_6

theorem theorem_6_7_a (hα : MonotoneOn α (Icc a b)) (B : BoundedOnInterval f a b)
    (R : Refines a b Q P) (h : UpperSum f α P a b - LowerSum f α P a b < ε) :
    UpperSum f α Q a b - LowerSum f α Q a b < ε :=
  lt_of_le_of_lt (sub_le_sub (theorem_6_4 hα B R).2 (theorem_6_4 hα B R).1) h
noncomputable abbrev GapPersistsUnderRefinement := @theorem_6_7_a

theorem helper_subtract (P : List ℝ) (W V : ℝ → ℝ → ℝ) (a b : ℝ) :
    CellSum P (fun x y => W x y - V x y) a b = CellSum P W a b - CellSum P V a b := by
  simpa [sub_eq_add_neg] using helper_linear P W V 1 (-1) a b
noncomputable abbrev CellSumDifference := @helper_subtract

theorem helper_gap (P : List ℝ) (f α : ℝ → ℝ) (a b : ℝ) :
    UpperSum f α P a b - LowerSum f α P a b =
      CellSum P (fun x y => (CellSup f x y-CellInf f x y)*(α y-α x)) a b := by
  simp only [sub_mul,helper_subtract]
  rfl
noncomputable abbrev SumOfWeightedOscillations := @helper_gap

theorem theorem_6_7_b (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (h : UpperSum f α P a b - LowerSum f α P a b < ε)
    (s t : ℝ → ℝ → ℝ)
    (T : ∀ x y, a ≤ x → x ≤ y → y ≤ b → s x y ∈ Icc x y ∧ t x y ∈ Icc x y) :
    CellSum P (fun x y => |f (s x y) - f (t x y)| * (α y-α x)) a b < ε := by
  rw [helper_gap] at h
  apply lt_of_le_of_lt _ h
  apply helper_compare P hab
  intro x y hx hxy hy
  obtain ⟨S,T'⟩ := T x y hx hxy hy
  obtain ⟨l,u⟩ := helper_extrema B hx hy S
  obtain ⟨l',u'⟩ := helper_extrema B hx hy T'
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩)
    (definition_6_2_bounds hα hx hxy hy).2.1
noncomputable abbrev WeightedTagDiscrepancy := @theorem_6_7_b

theorem theorem_6_7_tags (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (P : List ℝ) (s : ℝ → ℝ → ℝ)
    (T : ∀ x y, a ≤ x → x ≤ y → y ≤ b → s x y ∈ Icc x y) :
    CellSum P (fun x y => f (s x y)*(α y-α x)) a b ∈
      Icc (LowerSum f α P a b) (UpperSum f α P a b) := by
  constructor
  · exact helper_compare P hab fun x y hx l hy => mul_le_mul_of_nonneg_right
      (helper_extrema B hx hy (T x y hx l hy)).1 (definition_6_2_bounds hα hx l hy).2.1
  exact helper_compare P hab fun x y hx l hy => mul_le_mul_of_nonneg_right
    (helper_extrema B hx hy (T x y hx l hy)).2 (definition_6_2_bounds hα hx l hy).2.1
noncomputable abbrev TagsBetweenDarbouxSums := @theorem_6_7_tags

theorem theorem_6_7 (H : RSIntegrable f α a b)
    (h : UpperSum f α P a b - LowerSum f α P a b < ε) (s : ℝ → ℝ → ℝ)
    (T : ∀ x y, a ≤ x → x ≤ y → y ≤ b → s x y ∈ Icc x y) :
    |CellSum P (fun x y => f (s x y)*(α y-α x)) a b - RSIntegral f α a b| < ε := by
  obtain ⟨hab,hα,B,E⟩ := H
  obtain ⟨l,u⟩ := theorem_6_7_tags hab hα B P s T
  obtain ⟨L,U⟩ := theorem_6_6_sandwich hab hα B P
  change |_-LowerIntegral f α a b| < ε
  rw [abs_lt]
  constructor <;> linarith
noncomputable abbrev TaggedSumErrorBound := @theorem_6_7

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
