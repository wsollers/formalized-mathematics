import Zorich.MathematicalAnalysis2.Chapter10.ImplicitPartialMatrices
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Metric Set

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

-- PDF 119:55–120:44. The scalar partials need only be continuous
-- at the base point. Use the mean value estimate along one axis at a time.
private theorem estimateAlongOneAxis (G : E → E) (u : E) (j : Fin n) (a : ℝ)
    (D : E → E) (L : ℝ) {p : E} {R : ℝ}
    (first : u ∈ ball p R) (last : u + a • e j ∈ ball p R)
    (axisDerivative : ∀ v ∈ ball p R, HasDerivAt (fun t : ℝ => G (v + t • e j)) (D v) 0)
    (bound : ∀ v ∈ ball p R, ‖D v‖ ≤ L) :
    ‖G (u + a • e j) - G u‖ ≤ ‖a‖ * L := by
  let path := fun t : ℝ => u + (t * a) • e j
  have inside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ ball p R := by
    have segment := convex_ball p R first last (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul,
      smul_smul] using segment
  have along (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (G ∘ path) (a • D (path t)) (Icc 0 1) t := by
    have speed : HasDerivAt (fun s : ℝ => (s - t) * a) a t := by
      simpa using ((hasDerivAt_id' t).sub_const t).mul_const a
    have line := (axisDerivative (path t) (inside t ht)).scomp_of_eq t speed (by simp)
    have same : (fun b : ℝ => G (path t + b • e j)) ∘ (fun s => (s - t) * a) =
        G ∘ path := by
      funext s
      simp only [Function.comp_apply, path, add_assoc, ← add_smul, sub_mul, add_sub_cancel]
    rw [same] at line
    exact line.hasDerivWithinAt
  have estimate := norm_image_sub_le_of_norm_deriv_le_segment_01' along (C := ‖a‖ * L)
    (fun t ht => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (bound _ (inside t (Ico_subset_Icc_self ht))) (norm_nonneg _))
  simpa [path] using estimate

-- Take partial sums of the coordinate increments from y to z.
-- All intermediate points stay in the larger ball by the triangle inequality.
theorem estimateFromAxisDerivatives (G : E → E) (D : E → Fin n → E)
    {p : E} {r R L : ℝ} (radius : (2 * n + 1 : ℝ) * r < R) (positive : 0 ≤ L)
    (axisDerivative : ∀ v ∈ ball p R, ∀ j, HasDerivAt (fun t : ℝ => G (v + t • e j)) (D v j) 0)
    (bound : ∀ v ∈ ball p R, ∀ j, ‖D v j‖ ≤ L)
    {y z : E} (first : y ∈ closedBall p r) (last : z ∈ closedBall p r) :
    ‖G z - G y‖ ≤ (n * L) * ‖z - y‖ := by
  let step := fun j : Fin n => (z - y) j • e j
  let point := fun s : Finset (Fin n) => y + ∑ j ∈ s, step j
  have distance : ‖z - y‖ ≤ 2 * r := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle_right z y p).trans (add_le_add last first)
  have inside (s : Finset (Fin n)) : point s ∈ ball p R := by
    have size : (s.card : ℝ) ≤ n := by
      exact_mod_cast (show s.card ≤ n by simpa using Finset.card_le_univ s)
    have displacement : ‖∑ j ∈ s, step j‖ ≤ n * (2 * r) := by
      refine (norm_sum_le _ _).trans ?_
      have oneStep (j : Fin n) (_ : j ∈ s) : ‖step j‖ ≤ ‖z - y‖ := by
        rw [show step j = (z - y) j • e j from rfl, norm_smul, (e).norm_eq_one, mul_one]
        exact PiLp.norm_apply_le _ _
      refine (Finset.sum_le_sum oneStep).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul size distance (norm_nonneg _) (by positivity)
    apply lt_of_le_of_lt (dist_triangle (point s) y p)
    rw [dist_eq_norm, show point s = y + ∑ j ∈ s, step j from rfl, add_sub_cancel_left]
    exact (add_le_add displacement (mem_closedBall.mp first)).trans_lt (by linarith)
  have pathBound (s : Finset (Fin n)) : ‖G (point s) - G y‖ ≤ (s.card * L) * ‖z - y‖ := by
    induction s using Finset.induction_on with
    | empty => simp [point]
    | @insert j s fresh previous =>
      have next : point (insert j s) = point s + (z - y) j • e j := by
        simp only [point, Finset.sum_insert fresh, step, add_comm ((z - y) j • e j), add_assoc]
      have endpoint := inside (insert j s)
      rw [next] at endpoint ⊢
      have increment := estimateAlongOneAxis G (point s) j ((z - y) j) (fun v => D v j) L
        (inside s) endpoint (fun v hv => axisDerivative v hv j) (fun v hv => bound v hv j)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (G (point s)) _).trans ?_
      have small := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (z - y) j) positive
      refine (add_le_add (increment.trans small) previous).trans ?_
      rw [Finset.card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
  have finish : point Finset.univ = z := by
    unfold point step
    rw [show (∑ j, (z - y) j • e j) = z - y from (e).sum_repr (z - y), add_sub_cancel]
  simpa only [finish, Finset.card_univ, Fintype.card_fin] using pathBound Finset.univ

end
end Zorich.MathematicalAnalysis2.Chapter10
