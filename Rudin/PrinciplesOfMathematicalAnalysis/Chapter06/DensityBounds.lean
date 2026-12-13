import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.AtomicSeries
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.MeanValue

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {d : ℝ → ℝ}

theorem helper_multiply_bound (B : BoundedOnInterval f a b) (D : BoundedOnInterval d a b) :
    BoundedOnInterval (fun t => f t*d t) a b := by
  obtain ⟨K,H⟩ := B
  obtain ⟨L,J⟩ := D
  refine ⟨K*L,fun t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (H t ht) (J t ht) (abs_nonneg _) ((abs_nonneg _).trans (H t ht))
noncomputable abbrev BoundedProduct := @helper_multiply_bound

theorem helper_weighted_extrema (l : x ≤ y) (hc : 0 ≤ c)
    (H : ∀ t ∈ Icc x y, m ≤ f t*c ∧ f t*c ≤ M) :
    m ≤ CellInf f x y*c ∧ CellSup f x y*c ≤ M := by
  rcases hc.eq_or_lt with e|p
  · subst c; simpa using H x (left_mem_Icc.mpr l)
  have E := helper_cell_bounds (f := f) l
    (fun t ht => (div_le_iff₀ p).mpr (H t ht).1)
    (fun t ht => (le_div_iff₀ p).mpr (H t ht).2)
  exact ⟨(div_le_iff₀ p).mp E.1,(le_div_iff₀ p).mp E.2.2⟩
noncomputable abbrev WeightedCellExtrema := @helper_weighted_extrema

theorem theorem_6_17_cell
    (C : ContinuousOn α (Icc a b)) (D : ∀ t ∈ Ioo a b, HasDerivAt α (d t) t)
    (B : BoundedOnInterval d a b) (H : ∀ t ∈ Icc a b, |f t| ≤ M)
    (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) (t : ℝ) (ht : t ∈ Icc x y) :
    |f t*(α y-α x) - (f t*d t)*(y-x)| ≤ M*((CellSup d x y-CellInf d x y)*(y-x)) := by
  rcases l.eq_or_lt with e|p
  · subst y; simp
  obtain ⟨u,hu,E⟩ := Chapter05.theorem_5_10 (F := d) p (C.mono (Icc_subset_Icc hx hy))
    (fun u hu => D u ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩)
  obtain ⟨u₁,u₂⟩ := helper_extrema B hx hy (Ioo_subset_Icc_self hu)
  obtain ⟨t₁,t₂⟩ := helper_extrema B hx hy ht
  rw [E,show f t*((y-x)*d u)-f t*d t*(y-x) = f t*((d u-d t)*(y-x)) by ring,
    abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr l)]
  have K := H t (Icc_subset_Icc hx hy ht)
  exact mul_le_mul K (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩)
    (sub_nonneg.mpr l)) (by positivity) ((abs_nonneg _).trans K)
noncomputable abbrev DensityTagComparison := @theorem_6_17_cell

theorem helper_density_compare (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (hβ : MonotoneOn β (Icc a b)) (B : BoundedOnInterval g a b)
    (H : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∀ t ∈ Icc x y,
      |f t*(α y-α x)-g t*(β y-β x)| ≤ W x y) (P : List ℝ) :
    UpperSum f α P a b ≤ UpperSum g β P a b + CellSum P W a b ∧
    LowerSum g β P a b - CellSum P W a b ≤ LowerSum f α P a b := by
  have A (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :
      CellInf g x y*(β y-β x)-W x y ≤ CellInf f x y*(α y-α x) ∧
      CellSup f x y*(α y-α x) ≤ CellSup g x y*(β y-β x)+W x y := by
    apply helper_weighted_extrema (f := f) (c := α y-α x) l (definition_6_2_bounds hα hx l hy).2.1
    intro t ht
    obtain ⟨L,U⟩ := helper_extrema B hx hy ht
    have T : 0 ≤ β y-β x := (definition_6_2_bounds hβ hx l hy).2.1
    obtain ⟨J,K⟩ := abs_le.mp (H x y hx l hy t ht)
    exact ⟨by linarith [mul_le_mul_of_nonneg_right L T],by linarith [mul_le_mul_of_nonneg_right U T]⟩
  unfold UpperSum LowerSum definition_6_2_upper definition_6_2_lower
  rw [← helper_add_sum,← helper_subtract]
  exact ⟨helper_compare P hab fun x y hx l hy => (A x y hx l hy).2,
    helper_compare P hab fun x y hx l hy => (A x y hx l hy).1⟩
noncomputable abbrev DarbouxBoundsFromTagComparison := @helper_density_compare

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
