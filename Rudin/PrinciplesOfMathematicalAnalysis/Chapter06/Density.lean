import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.DensityBounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {d : ℝ → ℝ}

theorem helper_transfer_order (hα : MonotoneOn α (Icc a b)) (hβ : MonotoneOn β (Icc a b))
    (B : BoundedOnInterval f a b) (K : BoundedOnInterval g a b)
    (D : RiemannIntegrable d a b) (hp : 0 ≤ M)
    (H : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∀ t ∈ Icc x y,
      |f t*(α y-α x)-g t*(β y-β x)| ≤ M*((CellSup d x y-CellInf d x y)*(y-x))) :
    UpperIntegral f α a b ≤ UpperIntegral g β a b ∧
    LowerIntegral g β a b ≤ LowerIntegral f α a b := by
  have A (ε : ℝ) (he : 0 < ε) :
      UpperIntegral f α a b ≤ UpperIntegral g β a b + ε ∧
      LowerIntegral g β a b - ε ≤ LowerIntegral f α a b := by
    obtain ⟨δ,hδ,L⟩ := helper_budget M (half_pos he)
    obtain ⟨P,U⟩ := helper_gap_small D hδ
    obtain ⟨Q,V,Z⟩ := theorem_6_6_approx D.1 hβ K (half_pos he)
    have R := definition_6_3_common P Q a b
    have J := helper_gap_refine D.2.1 D.2.2.1 R.1
    have W := (mul_le_mul_of_nonneg_left (J.trans U.le) hp).trans_lt
      (by rw [mul_comm]; exact L : M*δ < ε/2)
    obtain ⟨l,u⟩ := theorem_6_4 hβ K R.2
    obtain ⟨X,Y⟩ := theorem_6_6_sandwich D.1 hα B (P++Q)
    have T := helper_density_compare D.1 hα hβ K H (P++Q)
    unfold Gap helper_gap_size at W
    rw [helper_gap] at W
    simp only [id_eq] at W
    rw [helper_scale_sum] at T
    constructor <;> linarith [T.1,T.2]
  constructor
  · by_contra! h
    linarith [(A _ (half_pos (sub_pos.mpr h))).1]
  by_contra! h
  linarith [(A _ (half_pos (sub_pos.mpr h))).2]
noncomputable abbrev TransferDarbouxOrderThroughDensity := @helper_transfer_order

theorem theorem_6_17_extrema (hα : MonotoneOn α (Icc a b)) (C : ContinuousOn α (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt α (d t) t) (D : RiemannIntegrable d a b)
    (B : BoundedOnInterval f a b) :
    UpperIntegral f α a b = UpperIntegral (fun t => f t*d t) id a b ∧
    LowerIntegral f α a b = LowerIntegral (fun t => f t*d t) id a b := by
  have K := helper_multiply_bound B D.2.2.1
  obtain ⟨M,H⟩ := B
  have hp := (abs_nonneg _).trans (H a (left_mem_Icc.mpr D.1))
  have R := helper_transfer_order hα D.2.1 ⟨M,H⟩ K D hp (fun _ _ => theorem_6_17_cell C h D.2.2.1 H)
  have S := helper_transfer_order D.2.1 hα K ⟨M,H⟩ D hp (fun x y hx l hy t ht => by
    rw [abs_sub_comm]; exact theorem_6_17_cell C h D.2.2.1 H hx l hy t ht)
  exact ⟨le_antisymm R.1 S.1,le_antisymm S.2 R.2⟩
noncomputable abbrev DensityEqualityOfBothExtrema := @theorem_6_17_extrema

theorem theorem_6_17 (hα : MonotoneOn α (Icc a b)) (C : ContinuousOn α (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt α (d t) t) (D : RiemannIntegrable d a b)
    (B : BoundedOnInterval f a b) :
    (RSIntegrable f α a b ↔ RiemannIntegrable (fun t => f t*d t) a b) ∧
    RSIntegral f α a b = RiemannIntegral (fun t => f t*d t) a b := by
  obtain ⟨U,L⟩ := theorem_6_17_extrema hα C h D B
  exact ⟨⟨fun H => ⟨D.1,D.2.1,helper_multiply_bound B D.2.2.1,L.symm.trans (H.2.2.2.trans U)⟩,
    fun H => ⟨D.1,hα,B,L.trans (H.2.2.2.trans U.symm)⟩⟩,L⟩
noncomputable abbrev StieltjesReductionToDerivativeDensity := @theorem_6_17

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
