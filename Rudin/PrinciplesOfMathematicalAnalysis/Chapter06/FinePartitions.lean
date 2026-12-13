import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Criterion
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

def helper_cell (P : List ℝ) (x y : ℝ) : Prop :=
  ∀ t ∈ P, ¬(x < t ∧ t < y)
noncomputable abbrev Uncut := @helper_cell

theorem helper_local_compare (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Uncut P x y → W x y ≤ V x y) :
    CellSum P W a b ≤ CellSum P V a b := by
  induction P generalizing a b with
  | nil => exact h a b le_rfl hab le_rfl (by intro t ht; simp at ht)
  | cons t P ih =>
    rw [helper_cons,helper_cons]
    have K (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) (u : Uncut P x y)
        (k : ¬(x < t ∧ t < y)) : W x y ≤ V x y := by
      apply h x y hx l hy
      intro r hr
      rcases List.mem_cons.mp hr with e|e
      · subst r; exact k
      exact u r e
    split
    next ht =>
      exact add_le_add (ih ht.1.le fun x y hx l hy u =>
        K x y hx l (hy.trans ht.2.le) u (fun e => e.2.not_ge hy))
        (ih ht.2.le fun x y hx l hy u =>
          K x y (ht.1.le.trans hx) l hy u (fun e => e.1.not_ge hx))
    next ht =>
      exact ih hab fun x y hx l hy u => K x y hx l hy u
        (fun e => ht ⟨hx.trans_lt e.1,e.2.trans_le hy⟩)
noncomputable abbrev SumComparisonOnUncutCells := @helper_local_compare

theorem helper_fine (a b : ℝ) (he : 0 < ε) :
    ∃ P : List ℝ, ∀ x y, a ≤ x → x ≤ y → y ≤ b → Uncut P x y → y-x < ε := by
  classical
  obtain ⟨s,hs,H⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := a) (b := b)).totallyBounded _ (half_pos he)
  refine ⟨hs.toFinset.toList,fun x y hx l hy U => ?_⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp (H (show (x+y)/2 ∈ Icc a b from ⟨by linarith,by linarith⟩))
  obtain ⟨hT,hb⟩ := mem_iUnion.mp ht
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb
  by_contra! h
  exact U t (by simpa using hT) ⟨by linarith,by linarith⟩
noncomputable abbrev ArbitrarilyFinePartitions := @helper_fine

theorem helper_compact_bound (h : ContinuousOn f (Icc a b)) :
    BoundedOnInterval f a b := by
  obtain ⟨K,H⟩ := (isCompact_Icc.image_of_continuousOn h.abs).bddAbove
  exact ⟨K,fun t ht => H (mem_image_of_mem _ ht)⟩
noncomputable abbrev BoundednessByCompactness := @helper_compact_bound

theorem helper_oscillation (B : BoundedOnInterval f a b)
    (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b)
    (h : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, f u - f v ≤ m) :
    CellSup f x y - CellInf f x y ≤ m := by
  have N := (nonempty_Icc.mpr l).image f
  apply sub_le_iff_le_add.mpr
  apply csSup_le N
  rintro _ ⟨u,hu,rfl⟩
  apply sub_le_iff_le_add'.mp
  apply le_csInf N
  exact forall_mem_image.mpr fun v hv => by linarith [h u hu v hv]
noncomputable abbrev OscillationFromPairwiseBounds := @helper_oscillation

theorem helper_budget (M : ℝ) (he : 0 < ε) : ∃ η > 0, η*M < ε := by
  refine ⟨ε/(|M|+1),by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self M) he.le]
noncomputable abbrev PositiveErrorBudget := @helper_budget

theorem theorem_6_8_gap (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (P : List ℝ)
    (H : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Uncut P x y → CellSup f x y-CellInf f x y ≤ m) :
    UpperSum f α P a b - LowerSum f α P a b ≤ m*(α b-α a) := by
  rw [helper_gap,← helper_telescoping P α m]
  exact helper_local_compare hab fun x y hx l hy u => mul_le_mul_of_nonneg_right (H x y hx l hy u)
    (definition_6_2_bounds hα hx l hy).2.1
noncomputable abbrev UniformOscillationGap := @theorem_6_8_gap

theorem theorem_6_8 (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (h : ContinuousOn f (Icc a b)) : RSIntegrable f α a b := by
  have B := helper_compact_bound h
  apply (theorem_6_6 hab hα B).mpr
  intro ε he
  obtain ⟨η,hη,E⟩ := helper_budget (α b-α a) he
  obtain ⟨δ,hδ,D⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h) η hη
  obtain ⟨P,T⟩ := helper_fine a b hδ
  refine ⟨P,lt_of_le_of_lt (theorem_6_8_gap hab hα P ?_) E⟩
  intro x y hx l hy U
  apply helper_oscillation B hx l hy
  intro u hu v hv
  have J := T x y hx l hy U
  have A : dist u v < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have K := D u (Icc_subset_Icc hx hy hu) v (Icc_subset_Icc hx hy hv) A
  rw [Real.dist_eq] at K
  exact (le_abs_self _).trans K.le
noncomputable abbrev ContinuousStieltjesIntegrability := @theorem_6_8

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
