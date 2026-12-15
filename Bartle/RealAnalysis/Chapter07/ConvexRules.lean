import Bartle.RealAnalysis.Chapter07.ErrorBounds
import Bartle.RealAnalysis.Chapter06.Convexity

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set MeasureTheory Real
variable {a b : ℝ} {f : ℝ → ℝ} {m n : ℕ}

theorem convexCell (l : a < b) (C : ContinuousOn f (Icc a b)) (H : ConvexOn ℝ (Icc a b) f) :
    mpanel f a b ≤ J f a b ∧ J f a b ≤ tr f a b := by
  have M : MapsTo (fun x => a+b-x) (Icc a b) (Icc a b) :=
    fun _ i => ⟨by linarith [i.2],by linarith [i.1]⟩
  have D := C.comp (show ContinuousOn (fun x => a+b-x) (Icc a b) by fun_prop) M
  have E : J (fun x => f (a+b-x)) a b = J f a b := by
    unfold J; rw [intervalIntegral.integral_comp_sub_left]; ring_nf
  have K := theorem_7_1_4_b (value l (theorem_7_2_6 l C)) (value l (theorem_7_2_6 l D))
  change HasR (fun x => f x+f (a+b-x)) a b (J f a b+J (fun x => f (a+b-x)) a b) at K
  rw [E] at K
  have P := theorem_7_1_4_c l (example_7_1_3_a (2*f ((a+b)/2)) a b) K (by
    intro x i
    have Q := H.2 i (M i) (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    simp only [smul_eq_mul,show 1/2*x+1/2*(a+b-x) = (a+b)/2 by ring] at Q; linarith)
  have Q := theorem_7_1_4_c l K (example_7_1_3_a (f a+f b) a b) (by
    intro x i
    obtain ⟨t,j,e,w⟩ := figure_6_4_1 ordConnected_Icc H (left_mem_Icc.mpr l.le)
      (right_mem_Icc.mpr l.le) l i
    have A := H.2 (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) j.1 (sub_nonneg.mpr j.2)
      (by ring)
    simp only [smul_eq_mul,show t*a+(1-t)*b = a+b-x by rw [e]; ring] at A
    linarith)
  unfold mpanel tr; constructor <;> linarith

theorem convexGrid (l : a < b) (C : ContinuousOn f (Icc a b))
    (H : ConvexOn ℝ (Icc a b) f) (p : 0 < m) (q : 0 < n) :
    midpointRule f a b m ≤ J f a b ∧ J f a b ≤ trap f a b n := by
  have B {k i : ℕ} (u : 0 < k) (v : i ∈ Finset.range k) :
      mpanel f (node a b k i) (node a b k (i+1)) ≤ J f (node a b k i) (node a b k (i+1)) ∧
      J f (node a b k i) (node a b k (i+1)) ≤ tr f (node a b k i) (node a b k (i+1)) := by
    obtain ⟨A,W,Z⟩ := grid l u (Finset.mem_range.mp v)
    exact convexCell W (C.mono (Icc_subset_Icc A Z))
      (H.subset (Icc_subset_Icc A Z) (convex_Icc _ _))
  have r := theorem_7_2_6 l C
  constructor
  · rw [midCells,← gridIntegral l p r]
    exact Finset.sum_le_sum fun _ i => (B p i).1
  rw [trapCells _ _ _ q,← gridIntegral l q r]
  exact Finset.sum_le_sum fun _ i => (B q i).2

theorem concaveGrid (l : a < b) (C : ContinuousOn f (Icc a b))
    (H : ConcaveOn ℝ (Icc a b) f) (p : 0 < m) (q : 0 < n) :
    trap f a b n ≤ J f a b ∧ J f a b ≤ midpointRule f a b m := by
  obtain ⟨A,B⟩ := convexGrid l C.neg H.neg p q
  rw [trapCells _ _ _ q] at B ⊢
  rw [midCells] at A ⊢
  simp only [combine,mpanel,tr,Pi.neg_apply,← neg_add,mul_neg,neg_div,Finset.sum_neg_distrib,
    J,intervalIntegral.integral_neg,neg_le_neg_iff] at *
  exact ⟨B,A⟩

theorem p235_l40_corrected (l : a < b) (C : ContinuousOn f (Icc a b))
    (H : ConvexOn ℝ (Icc a b) f) (p : 0 < m) : midpointRule f a b m ≤ J f a b :=
  (convexGrid l C H p p).1

theorem p235_l40_counterexample :
    ConvexOn ℝ (Icc 0 1) (fun _ : ℝ => (1:ℝ)) ∧
    midpointRule (fun _ => 1) 0 1 1 = J (fun _ => 1) 0 1 :=
  ⟨convexOn_const (c := 1) (convex_Icc _ _),p234_l05_counterexample.2.2.2⟩

theorem p235_l63 :
    ConcaveOn ℝ (Icc 0 1) (fun x : ℝ => -x^4) ∧
    ConcaveOn ℝ (Icc 0 1) (fun x : ℝ => -(6*x^2-x^4)) ∧
    simpson (fun x => -x^4) 0 1 2 < J (fun x => -x^4) 0 1 ∧
    J (fun x => -(6*x^2-x^4)) 0 1 < simpson (fun x => -(6*x^2-x^4)) 0 1 2 := by
  obtain ⟨A,B,U,V⟩ := p235_l62
  refine ⟨A.neg,B.neg,?_,?_⟩
  · unfold J; rw [intervalIntegral.integral_neg]
    norm_num [simpson,spanel,combine,node,pitch,J] at U ⊢ <;> linarith
  unfold J; rw [intervalIntegral.integral_neg]
  norm_num [simpson,spanel,combine,node,pitch,J] at V ⊢ <;> linarith

theorem exercise_7_4_8 (l : a < b) (p : 0 < m) (q : 0 < n)
    (C : ContinuousOn f (Icc a b)) (F : DifferentiableOn ℝ f (Ioo a b))
    (G : DifferentiableOn ℝ (deriv f) (Ioo a b)) :
    ((∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x) →
      midpointRule f a b m ≤ J f a b ∧ J f a b ≤ trap f a b n) ∧
    ((∀ x ∈ Ioo a b, deriv (deriv f) x ≤ 0) →
      trap f a b n ≤ J f a b ∧ J f a b ≤ midpointRule f a b m) := by
  constructor
  · intro h
    apply convexGrid l C _ p q
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) C <;> rw [interior_Icc]
    exact F
    exact G
    exact h
  intro h
  apply concaveGrid l C _ p q
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) C <;> rw [interior_Icc]
  exact F
  exact G
  exact h

abbrev ExactConvexMidpoint := @p235_l40_counterexample
abbrev ConvexMidpointLowerBound := @p235_l40_corrected
abbrev ConcaveSimpsonBothSigns := @p235_l63
abbrev ConvexRuleSandwich := @exercise_7_4_8

end
end Bartle.RealAnalysis.Chapter07
