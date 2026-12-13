import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Density

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

def theorem_6_20_primitive (f : ℝ → ℝ) (a t : ℝ) := RiemannIntegral f a t
noncomputable abbrev IntegralPrimitive := @theorem_6_20_primitive

theorem helper_constant (h : a ≤ b) (hα : MonotoneOn α (Icc a b)) (m : ℝ) :
    RSIntegrable (fun _ => m) α a b ∧ RSIntegral (fun _ => m) α a b = m*(α b-α a) := by
  have H := theorem_6_8 h hα (continuousOn_const (c := m))
  obtain ⟨L,U⟩ := helper_sandwich H []
  obtain ⟨A,_,B⟩ := definition_6_2_sum_bounds (f := fun _ => m) (m := m) (M := m) h hα
    (fun _ _ => ⟨le_rfl,le_rfl⟩) []
  exact ⟨H,le_antisymm (U.trans B) (A.trans L)⟩
noncomputable abbrev IntegralOfConstant := @helper_constant

theorem theorem_6_20_diff (H : RiemannIntegrable f a b)
    (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :
    RiemannIntegrable f x y ∧
      IntegralPrimitive f a y - IntegralPrimitive f a x = RiemannIntegral f x y := by
  have T := theorem_6_12_c (theorem_6_12_c H (hx.trans l) hy).1 hx l
  exact ⟨T.2.1,sub_eq_iff_eq_add'.mpr T.2.2.symm⟩
noncomputable abbrev PrimitiveIncrement := @theorem_6_20_diff

theorem theorem_6_20_lipschitz (H : RiemannIntegrable f a b)
    (B : ∀ t ∈ Icc a b, |f t| ≤ M) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (IntegralPrimitive f a x) (IntegralPrimitive f a y) ≤ M*dist x y := by
  have T (u v : ℝ) (p : a ≤ u) (q : u ≤ v) (r : v ≤ b) :
      dist (IntegralPrimitive f a v) (IntegralPrimitive f a u) ≤ M*dist v u := by
    obtain ⟨K,E⟩ := theorem_6_20_diff H p q r
    rw [Real.dist_eq,Real.dist_eq,E,abs_of_nonneg (sub_nonneg.mpr q)]
    exact theorem_6_12_d K fun t ht => B t (Icc_subset_Icc p r ht)
  rcases le_total y x with l|l
  · exact T y x hy.1 l hx.2
  rw [dist_comm,dist_comm x y]
  exact T x y hx.1 l hy.2
noncomputable abbrev PrimitiveLipschitzEstimate := @theorem_6_20_lipschitz

theorem theorem_6_20 (H : RiemannIntegrable f a b) :
    UniformContinuousOn (IntegralPrimitive f a) (Icc a b) := by
  obtain ⟨M,B⟩ := H.2.2.1
  have hM := (abs_nonneg _).trans (B _ (left_mem_Icc.mpr H.1))
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,T⟩ := helper_budget M he
  refine ⟨δ,hδ,fun u hu v hv h => (theorem_6_20_lipschitz H B hu hv).trans_lt ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right h.le hM).trans_lt T
noncomputable abbrev PrimitiveUniformContinuity := @theorem_6_20

theorem theorem_6_20_deriv (H : RiemannIntegrable f a b) (hc : c ∈ Icc a b)
    (C : ContinuousWithinAt f (Icc a b) c) :
    HasDerivWithinAt (IntegralPrimitive f a) (f c) (Icc a b) c := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,D⟩ := Metric.continuousWithinAt_iff.mp C _ (half_pos he)
  have S (u v : ℝ) (p : a ≤ u) (q : u < v) (r : v ≤ b) (l : c-δ < u) (k : v < c+δ) :
      dist (slope (IntegralPrimitive f a) u v) (f c) < ε := by
    obtain ⟨K,E⟩ := theorem_6_20_diff H p q.le r
    have A := helper_constant q.le (monotone_id.monotoneOn _) (f c)
    have J := helper_sub_integral K A.1
    have B := theorem_6_12_d J.1 (M := ε/2) (fun t ht => by
      have Z := D (Icc_subset_Icc p r ht) (by
        rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
      rw [Real.dist_eq] at Z
      exact Z.le)
    rw [J.2,A.2] at B
    simp only [id_eq] at B
    rw [Real.dist_eq,slope_def_field,E,div_sub' (sub_ne_zero.mpr q.ne'),mul_comm (v-u) (f c),
      abs_div,abs_of_pos (sub_pos.mpr q),div_lt_iff₀ (sub_pos.mpr q)]
    exact B.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (sub_pos.mpr q))
  refine ⟨δ,hδ,fun t ht h => ?_⟩
  rw [Real.dist_eq,abs_lt] at h
  rcases (show t ≠ c from ht.2).lt_or_gt with l|l
  · rw [slope_comm]
    exact S t c ht.1.1 l hc.2 (by linarith) (by linarith)
  exact S c t hc.1 l ht.1.2 (by linarith) (by linarith)
noncomputable abbrev DerivativeOfPrimitiveAtContinuityPoint := @theorem_6_20_deriv


variable {F G : ℝ → ℝ}

theorem theorem_6_21 (H : RiemannIntegrable f a b) (C : ContinuousOn F (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) :
    RiemannIntegral f a b = F b-F a := by
  have E (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :
      CellInf f x y*(y-x) ≤ 1*(F y-F x) ∧ 1*(F y-F x) ≤ CellSup f x y*(y-x) := by
    rcases l.eq_or_lt with e|p
    · subst y; simp
    obtain ⟨t,ht,h⟩ := Chapter05.theorem_5_10 (F := f) p (C.mono (Icc_subset_Icc hx hy))
      (fun u hu => D u ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩)
    rw [h,one_mul,mul_comm (y-x)]
    obtain ⟨L,U⟩ := helper_extrema H.2.2.1 hx hy (Ioo_subset_Icc_self ht)
    exact ⟨mul_le_mul_of_nonneg_right L (sub_nonneg.mpr p.le),
      mul_le_mul_of_nonneg_right U (sub_nonneg.mpr p.le)⟩
  apply helper_eq_of_sums H
  intro P
  have A := helper_telescoping P F 1 a b
  rw [one_mul] at A
  rw [← A]
  exact ⟨helper_compare P H.1 fun x y hx l hy => (E x y hx l hy).1,
    helper_compare P H.1 fun x y hx l hy => (E x y hx l hy).2⟩
noncomputable abbrev FundamentalTheoremOfCalculus := @theorem_6_21

theorem theorem_6_22 (H : RiemannIntegrable f a b) (K : RiemannIntegrable g a b)
    (C : ContinuousOn F (Icc a b)) (L : ContinuousOn G (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (E : ∀ t ∈ Ioo a b, HasDerivAt G (g t) t) :
    RiemannIntegral (fun t => F t*g t) a b = F b*G b-F a*G a -
      RiemannIntegral (fun t => f t*G t) a b := by
  have M := theorem_6_13 H (theorem_6_8 H.1 H.2.1 L)
  have N := theorem_6_13 (theorem_6_8 H.1 H.2.1 C) K
  have A := theorem_6_12 M N
  have T := theorem_6_21 A.1 (C.mul L) (fun t ht => (D t ht).mul (E t ht))
  change RSIntegral _ id a b = _ at T
  rw [A.2] at T
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans T)
noncomputable abbrev IntegrationByParts := @theorem_6_22

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
