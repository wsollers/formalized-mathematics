import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Partitions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_cell_bounds (h : x ≤ y) (l : ∀ t ∈ Icc x y, m ≤ f t)
    (u : ∀ t ∈ Icc x y, f t ≤ M) :
    m ≤ CellInf f x y ∧ CellInf f x y ≤ CellSup f x y ∧ CellSup f x y ≤ M := by
  have N := (nonempty_Icc.mpr h).image f
  have L : ∀ t ∈ f '' Icc x y, m ≤ t := forall_mem_image.mpr l
  have U : ∀ t ∈ f '' Icc x y, t ≤ M := forall_mem_image.mpr u
  exact ⟨le_csInf N L,csInf_le_csSup N ⟨m,L⟩ ⟨M,U⟩,csSup_le N U⟩
noncomputable abbrev CellExtremaBetweenBounds := @helper_cell_bounds

theorem helper_extrema (B : BoundedOnInterval f a b)
    (hx : a ≤ x) (hy : y ≤ b) (hz : z ∈ Icc x y) :
    CellInf f x y ≤ f z ∧ f z ≤ CellSup f x y := by
  obtain ⟨K,H⟩ := B
  have A (t : ℝ) (ht : t ∈ Icc x y) := abs_le.mp (H t (Icc_subset_Icc hx hy ht))
  exact ⟨csInf_le ⟨-K,forall_mem_image.mpr (fun t ht => (A t ht).1)⟩ (mem_image_of_mem f hz),
    le_csSup ⟨K,forall_mem_image.mpr (fun t ht => (A t ht).2)⟩ (mem_image_of_mem f hz)⟩
noncomputable abbrev ValueBetweenCellExtrema := @helper_extrema

theorem definition_6_2_sum_bounds (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (H : ∀ t ∈ Icc a b, m ≤ f t ∧ f t ≤ M) (P : List ℝ) :
    m*(α b-α a) ≤ LowerSum f α P a b ∧ LowerSum f α P a b ≤ UpperSum f α P a b ∧
    UpperSum f α P a b ≤ M*(α b-α a) := by
  have E (x y : ℝ) (hx : a ≤ x) (h : x ≤ y) (hy : y ≤ b) :=
    helper_cell_bounds (f := f) h
      (fun t ht => (H t (Icc_subset_Icc hx hy ht)).1)
      (fun t ht => (H t (Icc_subset_Icc hx hy ht)).2)
  rw [← helper_telescoping P α m,← helper_telescoping P α M]
  exact ⟨helper_compare P hab (fun x y hx h hy => mul_le_mul_of_nonneg_right
      (E x y hx h hy).1 (definition_6_2_bounds hα hx h hy).2.1),
    helper_compare P hab (fun x y hx h hy => mul_le_mul_of_nonneg_right
      (E x y hx h hy).2.1 (definition_6_2_bounds hα hx h hy).2.1),
    helper_compare P hab (fun x y hx h hy => mul_le_mul_of_nonneg_right
      (E x y hx h hy).2.2 (definition_6_2_bounds hα hx h hy).2.1)⟩
noncomputable abbrev StieltjesSumBounds := @definition_6_2_sum_bounds

theorem definition_6_1_bounds (hab : a ≤ b) (H : ∀ t ∈ Icc a b, m ≤ f t ∧ f t ≤ M)
    (P : List ℝ) :
    m*(b-a) ≤ LowerSum f id P a b ∧ LowerSum f id P a b ≤ UpperSum f id P a b ∧
      UpperSum f id P a b ≤ M*(b-a) :=
  definition_6_2_sum_bounds hab (monotone_id.monotoneOn _) H P
noncomputable abbrev RiemannSumBounds := @definition_6_1_bounds

theorem definition_6_2_exists (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) :
    IsLUB (range (fun P => LowerSum f α P a b)) (LowerIntegral f α a b) ∧
    IsGLB (range (fun P => UpperSum f α P a b)) (UpperIntegral f α a b) := by
  obtain ⟨K,H⟩ := B
  have S := definition_6_2_sum_bounds (f := f) hab hα
    (fun t ht => abs_le.mp (H t ht))
  exact ⟨isLUB_csSup (range_nonempty _) ⟨K*(α b-α a),forall_mem_range.mpr
      (fun P => (S P).2.1.trans (S P).2.2)⟩,
    isGLB_csInf (range_nonempty _) ⟨-K*(α b-α a),forall_mem_range.mpr
      (fun P => (S P).1.trans (S P).2.1)⟩⟩
noncomputable abbrev DarbouxExtremaExist := @definition_6_2_exists

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
