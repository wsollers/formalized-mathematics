import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Partitions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

def definition_6_3 (a b : ℝ) (Q P : List ℝ) : Prop :=
  PartitionVertices a b P ⊆ PartitionVertices a b Q
noncomputable abbrev Refines := @definition_6_3

theorem definition_6_3_union (a b : ℝ) (P Q : List ℝ) :
    PartitionVertices a b (P++Q) = PartitionVertices a b P ∪ PartitionVertices a b Q := by
  ext t
  simp [PartitionVertices,definition_6_1]
  tauto
noncomputable abbrev CommonRefinementVertices := @definition_6_3_union

theorem helper_cut (W : ℝ → ℝ → ℝ) (hc : c ∈ P) (ha : a < c) (hb : c < b) :
    CellSum P W a b = CellSum P W a c + CellSum P W c b := by
  induction P generalizing a b with
  | nil => simp at hc
  | cons t P ih =>
    simp only [helper_cons]
    rcases List.mem_cons.mp hc with e|h
    · subst t; simp [ha,hb]
    rcases lt_trichotomy t c with l|l|l
    · by_cases u : a < t
      · simp [u,l,l.trans hb,l.not_gt,ih h l hb,add_assoc]
      simp [u,l.not_gt,ih h ha hb]
    · subst t; simp [ha,hb]
    by_cases u : t < b
    · simp [u,l,ha.trans l,l.not_gt,ih h ha l,add_assoc]
    simp [u,l.not_gt,ih h ha hb]
noncomputable abbrev AdditivityAtExistingCut := @helper_cut

def helper_subdivision (W : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x t y, a ≤ x → x < t → t < y → y ≤ b → W x y ≤ W x t + W t y
noncomputable abbrev IncreasesUnderSplitting := @helper_subdivision

theorem helper_subdivide (H : IncreasesUnderSplitting W a b) (Q : List ℝ) :
    W a b ≤ CellSum Q W a b := by
  induction Q generalizing a b with
  | nil => exact le_rfl
  | cons t Q ih =>
    rw [helper_cons]
    split
    next ht =>
      exact (H a t b le_rfl ht.1 ht.2 le_rfl).trans (add_le_add
        (ih (a := a) (b := t) (fun x u y hx h k hy => H x u y hx h k (hy.trans ht.2.le)))
        (ih (a := t) (b := b) (fun x u y hx h k hy => H x u y (ht.1.le.trans hx) h k hy)))
    exact ih H
noncomputable abbrev SingleCellRefinementBound := @helper_subdivide

theorem helper_refine (H : IncreasesUnderSplitting W a b)
    (h : ∀ t ∈ P, a < t → t < b → t ∈ Q) :
    CellSum P W a b ≤ CellSum Q W a b := by
  induction P generalizing a b with
  | nil => exact helper_subdivide H Q
  | cons t P ih =>
    rw [helper_cons]
    have K (u : ℝ) (hu : u ∈ P) := h u (List.mem_cons_of_mem t hu)
    split
    next ht =>
      rw [helper_cut W (h t (by simp) ht.1 ht.2) ht.1 ht.2]
      exact add_le_add
        (ih (fun x u y hx h k hy => H x u y hx h k (hy.trans ht.2.le))
          (fun u hu l r => K u hu l (r.trans ht.2)))
        (ih (fun x u y hx h k hy => H x u y (ht.1.le.trans hx) h k hy)
          (fun u hu l r => K u hu (ht.1.trans l) r))
    exact ih H K
noncomputable abbrev GeneralRefinementComparison := @helper_refine

theorem helper_reorder (W : ℝ → ℝ → ℝ) (h : ∀ t ∈ P, t ∈ Ioo a b → t ∈ Q)
    (k : ∀ t ∈ Q, t ∈ Ioo a b → t ∈ P) :
    CellSum P W a b = CellSum Q W a b := by
  induction P generalizing a b with
  | nil =>
    have J : ∀ t ∈ Q, ¬(a < t ∧ t < b) := fun t ht H => List.not_mem_nil (k t ht H)
    clear k h
    induction Q with
    | nil => rfl
    | cons t Q ih =>
      rw [helper_cons,if_neg (J t (by simp))]
      exact ih fun u hu => J u (List.mem_cons_of_mem _ hu)
  | cons t P ih =>
    rw [helper_cons]
    have K (u : ℝ) (hu : u ∈ P) := h u (List.mem_cons_of_mem t hu)
    split
    next ht =>
      rw [helper_cut W (h t (by simp) ht) ht.1 ht.2]
      congr 1
      · exact ih (fun u hu l => K u hu ⟨l.1,l.2.trans ht.2⟩)
          (fun u hu l => (List.mem_cons.mp (k u hu ⟨l.1,l.2.trans ht.2⟩)).resolve_left l.2.ne)
      exact ih (fun u hu l => K u hu ⟨ht.1.trans l.1,l.2⟩)
        (fun u hu l => (List.mem_cons.mp (k u hu ⟨ht.1.trans l.1,l.2⟩)).resolve_left l.1.ne')
    next ht =>
      exact ih K fun u hu l => (List.mem_cons.mp (k u hu l)).resolve_left (by
        rintro rfl; exact ht l)
noncomputable abbrev CutOrderAndMultiplicityIrrelevant := @helper_reorder

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
