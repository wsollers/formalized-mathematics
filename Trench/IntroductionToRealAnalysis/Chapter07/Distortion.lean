import Trench.IntroductionToRealAnalysis.Chapter07.Substitution
import Lebl.BasicAnalysis2.Chapter10.Cantor

import Lebl.BasicAnalysis2.Chapter10.SubstitutionDetails

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open MeasureTheory hiding Content
open Lebl.BasicAnalysis2.Chapter10 Set Metric Matrix
open scoped Classical Matrix ENNReal
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

lemma rowControl (D : X ι →L[ℝ] X ι) {M : ℝ} (p : 0 ≤ M)
    (h : definition_7_3_9 (LinearMap.toMatrix' D.toLinearMap) ≤ M) : ‖D‖ ≤ M := by
  let A := LinearMap.toMatrix' D.toLinearMap
  apply D.opNorm_le_bound p
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg p (norm_nonneg x))).mpr
  intro i
  have k : (∑ j, |A i j|) ≤ M :=
    (Finset.le_sup' (fun i => ∑ j, |A i j|) (Finset.mem_univ i)).trans h
  have e : A *ᵥ x = D x := LinearMap.toMatrix'_mulVec D.toLinearMap x
  rw [← e,Real.norm_eq_abs,mulVec,dotProduct]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right k (norm_nonneg x))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,← Real.norm_eq_abs (x j)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)

-- Taking any uniform row bound includes the maximum and avoids choosing
-- a point attaining it. A cube here is a closed ball for the Pi norm.
theorem lemma_7_3_10 {x : X ι} {r M : ℝ} {G : X ι → X ι} (p : 0 ≤ r)
    (c : chart G (closedBall x r)) (A : X ι ≃L[ℝ] X ι) (q : 0 ≤ M)
    (h : ∀ y ∈ closedBall x r, definition_7_3_9
      (LinearMap.toMatrix' (fderiv ℝ (A.symm ∘ G) y).toLinearMap) ≤ M) :
    Content (G '' closedBall x r) ≤
      |A.toLinearEquiv.toLinearMap.det| * M^Fintype.card ι * Content (closedBall x r) := by
  have j := exercise_10_5_2 (isCompact_closedBall x r).isBounded (convex_closedBall x r)
  have t := (theorem_7_3_5 (isCompact_closedBall _ _) j c).2
  obtain ⟨u,o,k,d,_,_⟩ := c
  have w : ∀ y ∈ closedBall x r, DifferentiableAt ℝ (A.symm ∘ G) y :=
    fun y hy => A.symm.differentiableAt.comp y
      ((d.contDiffAt (o.mem_nhds (k hy))).differentiableAt one_ne_zero)
  have b := p114_l31 p w (fun y hy => rowControl _ q (h y hy))
  let B := closedBall (A.symm (G x)) (M*r)
  have s : G '' closedBall x r ⊆ A.toLinearEquiv.toLinearMap '' B := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨A.symm (G y),b (mem_image_of_mem _ hy),A.apply_symm_apply _⟩
  rw [contentVolume t,contentVolume j]
  apply (measureReal_mono s (show volume (A.toLinearEquiv.toLinearMap '' B) ≠ ∞ from
    ((isCompact_closedBall _ _).image A.continuous).measure_lt_top.ne)).trans
  unfold B
  simp only [measureReal_def,Measure.addHaar_image_linearMap,Measure.addHaar_closedBall_mul volume _ q p,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (pow_nonneg q _),
    Measure.addHaar_closedBall_center volume x r,Module.finrank_pi,mul_assoc]
  exact le_rfl

theorem p508_l12_corrected {x : X ι} {r : ℝ} {G : X ι → X ι}
    (p : 0 ≤ r) (c : chart G (closedBall x r)) :
    ∃ A : X ι ≃L[ℝ] X ι, A.toContinuousLinearMap = fderiv ℝ G x ∧
      ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closedBall x r, definition_7_3_9
        (LinearMap.toMatrix' (fderiv ℝ (A.symm ∘ G) y).toLinearMap) ≤ M) →
      Content (G '' closedBall x r) ≤ |Jac G x| * M^Fintype.card ι * Content (closedBall x r) := by
  have z : Jac G x ≠ 0 := by
    obtain ⟨_,_,k,_,_,h⟩ := c
    exact h x (k (mem_closedBall_self p))
  obtain ⟨A,e⟩ := derivativeEquiv z
  refine ⟨A,e,fun M q h => ?_⟩
  rw [Jac,p134_l65,← e]
  exact lemma_7_3_10 p c A q h

abbrev InverseNormalizedCubeDistortion := @lemma_7_3_10 -- 506:55-507:68
abbrev NormalizeAtTheCubeCenter := @p508_l12_corrected -- 508:4-16
end Trench.IntroductionToRealAnalysis.Chapter07
