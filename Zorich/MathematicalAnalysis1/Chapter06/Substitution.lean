import Zorich.MathematicalAnalysis1.Chapter06.Fundamental
import Mathlib.Algebra.BigOperators.Intervals

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral
variable {a b c d : ℝ} {f φ v : ℝ → ℝ}

-- 386:12-40 proposition ContinuousSubstitution | (6.47) Continuity of the outer function allows a fold in the inner one.
theorem proposition_6_3_3 (h : Chapter05.definition_5_7_1 (uIcc c d) φ v)
    (k : ContinuousOn v (uIcc c d)) (m : MapsTo φ (uIcc c d) (Icc a b))
    (l : φ c = a) (r : φ d = b) (u : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => f (φ t)*v t) (uIcc c d) ∧
      (∫ x in a..b, f x) = ∫ t in c..d, f (φ t)*v t := by
  have C : ContinuousOn φ (uIcc c d) := fun t ht => (h t ht).continuousWithinAt
  refine ⟨(u.comp C m).mul k,?_⟩
  have E := integral_comp_mul_deriv'' C (fun t ht =>
    ((h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    k (u.mono m.image_subset)
  simpa [l,r] using E.symm

def imageSum (f φ : ℝ → ℝ) (q : Tagged c d) :=
  ∑ i ∈ Finset.range q.p.n, f (φ (q.t i))*(φ (q.p.x (i+1))-φ (q.p.x i))

-- 387:16-21 claim ImageSums | Uniform continuity controls image mesh. For decreasing maps reverse the cell order and negate the sum.
theorem p387_l16 (h : ContinuousOn φ (Icc c d))
    (m : StrictMonoOn φ (Icc c d) ∨ StrictAntiOn φ (Icc c d))
    (u : p370_l48 f (φ c) (φ d)) (cd : c < d) :
    Tendsto (imageSum f φ) (FineFilter c d) (𝓝 (∫ t in φ c..φ d, f t)) := by
  have A := left_mem_Icc.mpr cd.le
  have B := right_mem_Icc.mpr cd.le
  have ne : φ c ≠ φ d := m.elim (fun z => (z A B cd).ne) (fun z => (z A B cd).ne')
  have U := (bridge (u.resolve_left ne)).2
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨η,hη,H⟩ := U ε he
  obtain ⟨δ,hδ,K⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous h) η hη
  refine fine_basis.eventually_iff.mpr ⟨δ,hδ,fun q hq => ?_⟩
  let p := q.p
  have S (i) (hi : i < p.n) : |φ (p.x (i+1))-φ (p.x i)| < η := by
    rw [← Real.dist_eq]
    apply K _ (node_mem p hi) _ (node_mem p hi.le)
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (p.inc i hi))]
    exact (width_le p hi).trans_lt hq
  rw [Real.dist_eq,abs_sub_comm]
  rcases m with m|m
  · have t := (m A B cd).le
    rw [min_eq_left t,max_eq_right t] at H
    let P : Division (φ c) (φ d) := ⟨p.n,p.pos,φ ∘ p.x,by simp [p.first],by simp [p.last],
      fun i hi => m (node_mem p hi.le) (node_mem p hi) (p.inc i hi)⟩
    let Q : Tagged (φ c) (φ d) := ⟨P,φ ∘ q.t,fun i hi =>
      ⟨m.monotoneOn (node_mem p hi.le) (inside p hi (q.mem i hi)) (q.mem i hi).1,
       m.monotoneOn (inside p hi (q.mem i hi)) (node_mem p hi) (q.mem i hi).2⟩⟩
    exact H Q ((Finset.sup'_lt_iff _).mpr fun i hi => (le_abs_self _).trans_lt (S i (Finset.mem_range.mp hi)))
  · have t := (m A B cd).le
    rw [min_eq_right t,max_eq_left t] at H
    let P : Division (φ d) (φ c) :=
      ⟨p.n,p.pos,fun i => φ (p.x (p.n-i)),by simp [p.last],by simp [p.first],by
        intro i hi
        have e : p.n-i = p.n-(i+1)+1 := by omega
        rw [e]
        exact m (node_mem p (by omega)) (node_mem p (by omega)) (p.inc _ (by omega))⟩
    let Q : Tagged (φ d) (φ c) := ⟨P,fun i => φ (q.t (p.n-1-i)),by
      intro i hi
      change i < p.n at hi
      let j := p.n-1-i
      have hj : j < p.n := by dsimp [j]; omega
      have w := inside p hj (q.mem j hj)
      change φ (q.t j) ∈ Icc (φ (p.x (p.n-i))) (φ (p.x (p.n-(i+1))))
      rw [show p.n-i = j+1 by dsimp [j]; omega,show p.n-(i+1) = j by dsimp [j]; omega]
      exact ⟨m.antitoneOn w (node_mem p hj) (q.mem j hj).2,
        m.antitoneOn (node_mem p hj.le) w (q.mem j hj).1⟩⟩
    have z := H Q ((Finset.sup'_lt_iff _).mpr (by
      intro i hi
      have r : i < p.n := Finset.mem_range.mp hi
      change φ (p.x (p.n-(i+1)))-φ (p.x (p.n-i)) < η
      rw [show p.n-i = p.n-(i+1)+1 by omega]
      exact (le_abs_self _).trans_lt (by rw [abs_sub_comm]; exact S _ (by omega))))
    have e : imageSum f φ q = -definition_6_1_3 f Q := by
      rw [imageSum,← Finset.sum_range_reflect,definition_6_1_3,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have r : i < p.n := Finset.mem_range.mp hi
      change f (φ (q.t (p.n-1-i))) * (φ (p.x (p.n-1-i+1))-φ (p.x (p.n-1-i))) =
        -(f (φ (q.t (p.n-1-i))) * (φ (p.x (p.n-(i+1)))-φ (p.x (p.n-i))))
      rw [show p.n-i = p.n-1-i+1 by omega,show p.n-(i+1) = p.n-1-i by omega]; ring
    rw [e,integral_symm,neg_sub_neg,abs_sub_comm]; exact z

-- 387:22-388:4 estimate MovingJacobian | Replace mean-value samples by the original tags at cost C times the derivative spread sum.
theorem p387_l22 (h : Chapter05.definition_5_7_1 (Icc c d) φ v)
    (k : Proper v c d) {C : ℝ} (B : ∀ t ∈ Icc c d, |f (φ t)| ≤ C) (q : Tagged c d) :
    |imageSum f φ q - definition_6_1_3 (fun t => f (φ t)*v t) q| ≤
      C * weight q.p (spread v q.p) := by
  rw [imageSum,definition_6_1_3,← Finset.sum_sub_distrib,weight,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have r := Finset.mem_range.mp hi
  have z := q.p.inc i r
  have S := inside q.p r
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope φ v z
    (fun t ht => (h t (S ht)).continuousWithinAt.mono S)
    (fun t ht => ((h t (S (Ioo_subset_Icc_self ht))).mono S).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have T := (p356_l50 (proposition_6_1_1 k) q.p r).1
    ⟨x,Ioo_subset_Icc_self hx,q.t i,q.mem i r,rfl⟩
  have eq : v x * dx q.p i = φ (q.p.x (i+1))-φ (q.p.x i) := (eq_div_iff (sub_pos.mpr z).ne').mp e
  rw [← eq,← mul_assoc,← sub_mul,← mul_sub,
    abs_mul,abs_mul,abs_of_pos (width_pos q.p r),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (B _ (S (q.mem i r))) T (abs_nonneg _)
    ((abs_nonneg _).trans (B _ (S (q.mem i r))))) (width_pos q.p r).le

-- 386:47-388:20 theorem MonotoneSubstitution | (6.48) The target interval is the hull of the endpoint values. No lower bound on the Jacobian.
theorem theorem_6_3_3 (cd : c < d) (h : Chapter05.definition_5_7_1 (Icc c d) φ v)
    (k : ContinuousOn v (Icc c d)) (m : StrictMonoOn φ (Icc c d) ∨ StrictAntiOn φ (Icc c d))
    (u : Proper f (min (φ c) (φ d)) (max (φ c) (φ d))) :
    Proper (fun t => f (φ t)*v t) c d ∧
      (∫ t in φ c..φ d, f t) = ∫ t in c..d, f (φ t)*v t := by
  have L := p387_l16 (fun t ht => (h t ht).continuousWithinAt) m (.inr u) cd
  obtain ⟨C,B⟩ := proposition_6_1_1 u
  have R (t) (ht : t ∈ Icc c d) : |f (φ t)| ≤ C := by
    apply B
    have A := left_mem_Icc.mpr cd.le
    have D := right_mem_Icc.mpr cd.le
    rcases m with r|r
    · exact ⟨min_le_of_left_le (r.monotoneOn A ht ht.1),le_max_of_le_right (r.monotoneOn ht D ht.2)⟩
    · exact ⟨min_le_of_right_le (r.antitoneOn ht D ht.2),le_max_of_le_left (r.antitoneOn A ht ht.1)⟩
  have V := corollary_6_1_1 cd k
  have H := (((proposition_6_1_2_prime cd).mp V).2).const_mul C
  rw [mul_zero] at H
  suffices T : HasRiemann (fun t => f (φ t)*v t) c d (∫ t in φ c..φ d, f t) from
    ⟨⟨cd,_,T⟩,unique cd T⟩
  apply p354_l23.mpr
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [H.eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp L _ (half_pos he)] with q hq hq'
  apply (dist_triangle _ (imageSum f φ q) _).trans_lt
  rw [dist_comm _ (imageSum f φ q),Real.dist_eq]
  exact (add_lt_add ((p387_l22 h V R q).trans_lt hq) hq').trans_eq (add_halves ε)

abbrev ContinuousSubstitution := @proposition_6_3_3
abbrev ImageSums := @p387_l16
abbrev MovingJacobian := @p387_l22
abbrev MonotoneSubstitution := @theorem_6_3_3
end
end Zorich.MathematicalAnalysis1.Chapter06
