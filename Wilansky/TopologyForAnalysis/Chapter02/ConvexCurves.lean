import Wilansky.TopologyForAnalysis.Chapter02.MetricRefinements
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set

-- The product topology is the ordinary plane topology. Distances below use the
-- Euclidean formula, not the product's maximum distance.
def planeDistance (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

def problem_2_3_202_formula (A B : Set (ℝ × ℝ)) : ℝ :=
  ⨆ p : A, ⨅ q : B, planeDistance p.val q.val
abbrev DirectedCurveGap := problem_2_3_202_formula

def symmetricConvexCurve (C : Set (ℝ × ℝ)) :=
  ∃ body : Set (ℝ × ℝ), IsCompact body ∧ Convex ℝ body ∧
    (interior body).Nonempty ∧ (∀ p ∈ body, -p ∈ body) ∧ C = frontier body

private def box (width : ℝ) := Icc (-width) width ×ˢ Icc (-1 : ℝ) 1
private abbrev rim (width : ℝ) := frontier (box width)

private theorem boxCurve {w : ℝ} (positive : 0 < w) : symmetricConvexCurve (rim w) := by
  refine ⟨box w,isCompact_Icc.prod isCompact_Icc,(convex_Icc _ _).prod (convex_Icc _ _),?_,?_,rfl⟩
  · rw [box,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨(0,0),⟨neg_lt_zero.2 positive,positive⟩,by norm_num⟩
  · rintro ⟨x,y⟩ ⟨⟨left,right⟩,⟨bottom,top⟩⟩
    exact ⟨⟨neg_le_neg right,neg_le.mp left⟩,⟨neg_le_neg top,neg_le.mp bottom⟩⟩

private theorem rimBound {w : ℝ} {p : ℝ × ℝ} (member : p ∈ rim w) : p ∈ box w :=
  (isClosed_Icc.prod isClosed_Icc).closure_subset (frontier_subset_closure member)

private theorem gapBound {w : ℝ} (positive : 0 < w) {B : Set (ℝ × ℝ)} (tip : (0,1) ∈ B)
    (point : rim w) : (⨅ q : B, planeDistance point.val q.val) ≤ Real.sqrt (w^2+4) := by
  refine ciInf_le_of_le ⟨0, forall_mem_range.2 fun _ => Real.sqrt_nonneg _⟩ ⟨(0,1),tip⟩ ?_
  obtain ⟨⟨left,right⟩,⟨bottom,top⟩⟩ := rimBound point.property
  apply Real.sqrt_le_sqrt
  change (point.val.1-0)^2 + (point.val.2-1)^2 ≤ w^2+4
  nlinarith [mul_nonneg (sub_nonneg.2 right) (sub_nonneg.2 left),
    mul_nonneg (sub_nonneg.2 bottom) (show 0 ≤ 3-point.val.2 by linarith)]

private theorem topTip {w : ℝ} (positive : 0 < w) : (0,1) ∈ rim w := by
  rw [rim, ← closure_sdiff_interior,box,interior_prod_eq,interior_Icc,interior_Icc]
  exact ⟨subset_closure ⟨⟨(neg_lt_zero.2 positive).le,positive.le⟩,by norm_num⟩,
    fun inside => lt_irrefl _ inside.2.2⟩

theorem problem_2_3_202 :
    ∃ A B, symmetricConvexCurve A ∧ symmetricConvexCurve B ∧ DirectedCurveGap A B < DirectedCurveGap B A := by
  have tip : (5,0) ∈ rim 5 := by
    rw [rim, ← closure_sdiff_interior,box,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨subset_closure (by norm_num),fun inside => lt_irrefl _ inside.1.2⟩
  haveI : Nonempty (rim 1) := ⟨⟨_,topTip one_pos⟩⟩
  refine ⟨rim 1,rim 5,boxCurve one_pos,boxCurve (by norm_num),?_⟩
  have upper : DirectedCurveGap (rim 1) (rim 5) ≤ 3 := ciSup_le fun point =>
    (gapBound one_pos (topTip (by norm_num : (0 : ℝ) < 5)) point).trans
      (Real.sqrt_le_iff.2 (by norm_num))
  have lower : 4 ≤ DirectedCurveGap (rim 5) (rim 1) := by
    refine le_ciSup_of_le ⟨Real.sqrt (5^2+4),
      forall_mem_range.2 (gapBound (by norm_num) (topTip one_pos))⟩ ⟨_,tip⟩ ?_
    refine le_ciInf fun q => ?_
    have right := (rimBound q.property).1.2
    change 4 ≤ Real.sqrt ((5 - q.val.1)^2 + (0 - q.val.2)^2)
    calc
      _ ≤ |5 - q.val.1| := by linarith [le_abs_self (5 - q.val.1)]
      _ = Real.sqrt ((5 - q.val.1)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith
abbrev DirectedCurveGapAsymmetric := problem_2_3_202

end Wilansky.TopologyForAnalysis.Chapter02
