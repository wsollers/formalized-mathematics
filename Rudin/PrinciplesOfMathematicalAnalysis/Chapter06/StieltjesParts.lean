import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Primitive

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem exercise_6_17 {G : ℝ → ℝ} (A : MonotoneOn α (Icc a b))
    (C : ContinuousOn G (Icc a b)) (H : RiemannIntegrable g a b)
    (D : ∀ t ∈ Ioo a b, HasDerivAt G (g t) t) :
    RiemannIntegrable (fun t => α t*g t) a b ∧ RSIntegrable G α a b ∧
    RiemannIntegral (fun t => α t*g t) a b =
      G b*α b-G a*α a-RSIntegral G α a b := by
  let f := fun t => α t*g t
  have K : RSIntegrable f id a b := theorem_6_13
    (theorem_6_9 H.1 (monotone_id.monotoneOn _) continuousOn_id (.inl A)) H
  have J := theorem_6_8 H.1 A C
  have E (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :
      CellInf f x y*(y-x)+CellInf G x y*(α y-α x) ≤ 1*(G y*α y-G x*α x) ∧
      1*(G y*α y-G x*α x) ≤ CellSup f x y*(y-x)+CellSup G x y*(α y-α x) := by
    rcases l.eq_or_lt with e|p
    · subst y; simp
    obtain ⟨t,ht,T⟩ := Chapter05.theorem_5_10 (F := g) p (C.mono (Icc_subset_Icc hx hy))
      (fun u hu => D u ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩)
    obtain ⟨i,j⟩ := helper_extrema K.2.2.1 hx hy (Ioo_subset_Icc_self ht)
    obtain ⟨k,m⟩ := helper_extrema J.2.2.1 hx hy (left_mem_Icc.mpr p.le)
    obtain ⟨r,s⟩ := helper_extrema J.2.2.1 hx hy (right_mem_Icc.mpr p.le)
    have u := sub_nonneg.mpr (A ⟨hx,p.le.trans hy⟩ ⟨hx.trans ht.1.le,ht.2.le.trans hy⟩ ht.1.le)
    have v := sub_nonneg.mpr (A ⟨hx.trans ht.1.le,ht.2.le.trans hy⟩ ⟨hx.trans p.le,hy⟩ ht.2.le)
    rw [show 1*(G y*α y-G x*α x) =
        f t*(y-x)+G x*(α t-α x)+G y*(α y-α t) by
          unfold f; linear_combination α t*T]
    constructor
    · linarith [mul_le_mul_of_nonneg_right i (sub_nonneg.mpr p.le),
        mul_le_mul_of_nonneg_right k u,mul_le_mul_of_nonneg_right r v]
    linarith [mul_le_mul_of_nonneg_right j (sub_nonneg.mpr p.le),
      mul_le_mul_of_nonneg_right m u,mul_le_mul_of_nonneg_right s v]
  have R (P : List ℝ) :
      LowerSum f id P a b + LowerSum G α P a b ≤ G b*α b-G a*α a ∧
      G b*α b-G a*α a ≤ UpperSum f id P a b + UpperSum G α P a b := by
    have T := helper_telescoping P (fun t => G t*α t) 1 a b
    rw [one_mul] at T
    rw [← T]
    unfold LowerSum UpperSum
    change CellSum P _ a b + CellSum P _ a b ≤ _ ∧ _ ≤ CellSum P _ a b + CellSum P _ a b
    rw [← helper_add_sum,← helper_add_sum]
    exact ⟨helper_compare P H.1 fun x y hx l hy => (E x y hx l hy).1,
      helper_compare P H.1 fun x y hx l hy => (E x y hx l hy).2⟩
  refine ⟨K,J,?_⟩
  change RSIntegral f id a b = _
  apply le_antisymm
  · by_contra! h
    obtain ⟨P,⟨_,l⟩,_,r⟩ := helper_pair K J (show 0 < (RSIntegral f id a b -
      (G b*α b-G a*α a-RSIntegral G α a b))/3 by linarith)
    linarith [(R P).1]
  by_contra! h
  obtain ⟨P,⟨l,_⟩,r,_⟩ := helper_pair K J (show 0 < (G b*α b-G a*α a-RSIntegral G α a b -
    RSIntegral f id a b)/3 by linarith)
  linarith [(R P).2]
noncomputable abbrev IntegrationByPartsForMonotoneIntegrator := @exercise_6_17

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
