import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.LocalInverse
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Contraction

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set X} {a : X} {f : X → Y} {A : X ≃L[ℝ] Y}

open Metric
open scoped NNReal
def helper_correction (A : X ≃L[ℝ] Y) (f : X → Y) (y : Y) (x : X) :=
  x + A.symm (y - f x)
noncomputable abbrev InverseCorrection := @helper_correction

variable {r c : ℝ}

theorem theorem_9_24_contraction (D : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (S : Convex ℝ s) (L : ∀ x ∈ s, ‖fderiv ℝ f x - (A : X →L[ℝ] Y)‖ ≤ c)
    (b : ‖(A.symm : Y →L[ℝ] X)‖ * c ≤ 1/2) (y : Y) :
    (∀ x, helper_correction A f y x = x ↔ f x = y) ∧
    ∀ x ∈ s, ∀ z ∈ s, dist (helper_correction A f y x) (helper_correction A f y z)
      ≤ 1/2 * dist x z := by
  constructor
  · intro x
    simp [helper_correction, sub_eq_zero, @eq_comm _ y (f x)]
  intro x hx z hz
  have q := S.norm_image_sub_le_of_norm_fderiv_le' D L hx hz
  have e : helper_correction A f y x - helper_correction A f y z =
      A.symm (f z - f x - A (z-x)) := by
    simp only [helper_correction, map_sub, A.symm_apply_apply]
    abel
  rw [dist_eq_norm, e, dist_comm x z, dist_eq_norm]
  refine ((A.symm : Y →L[ℝ] X).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left q (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
noncomputable abbrev LocalInverseContraction := @theorem_9_24_contraction

theorem theorem_9_24_ball (p : 0 < r) {y : Y}
    (h : ∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r,
      dist (helper_correction A f y x) (helper_correction A f y z) ≤ 1/2 * dist x z)
    (q : ‖(A.symm : Y →L[ℝ] X)‖ * dist y (f a) < r/2) :
    ∃ x ∈ closedBall a r, f x = y := by
  let G := helper_correction A f y
  have m := mem_closedBall_self (x := a) p.le
  have e : dist (G a) a < r/2 := by
    rw [dist_eq_norm, show G a - a = A.symm (y - f a) by simp [G, helper_correction]]
    rw [dist_eq_norm] at q
    exact ((A.symm : Y →L[ℝ] X).le_opNorm _).trans_lt q
  have M : MapsTo G (closedBall a r) (closedBall a r) := by
    intro z hz
    apply mem_closedBall.mpr
    refine (dist_triangle _ (G a) _).trans ?_
    have H : dist (G z) (G a) ≤ 1/2 * dist z a := h z hz a m
    linarith [mem_closedBall.mp hz]
  have H : ContractingWith (⟨1/2, by norm_num⟩ : ℝ≥0) (M.restrict G _ _) :=
    ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),
      LipschitzWith.of_dist_le_mul fun x z => h x x.property z z.property⟩
  obtain ⟨x, hx, F, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    M H m (edist_ne_top _ _)
  refine ⟨x, hx, ?_⟩
  exact (show y = f x by simpa [Function.IsFixedPt, G, helper_correction, sub_eq_zero] using F).symm
noncomputable abbrev LocalInverseBall := @theorem_9_24_ball

theorem theorem_9_24_bound {x z : X} (y : Y)
    (h : dist (helper_correction A f y x) (helper_correction A f y z) ≤ 1/2 * dist x z) :
    dist x z ≤ 2 * ‖(A.symm : Y →L[ℝ] X)‖ * dist (f x) (f z) := by
  have e : x - z = helper_correction A f y x - helper_correction A f y z +
      A.symm (f x - f z) := by
    simp only [helper_correction, map_sub]
    abel
  simp only [dist_eq_norm] at h ⊢
  have t := norm_add_le (helper_correction A f y x - helper_correction A f y z)
    (A.symm (f x - f z))
  rw [← e] at t
  have l : ‖A.symm (f x - f z)‖ ≤ ‖(A.symm : Y →L[ℝ] X)‖ * ‖f x - f z‖ :=
    (A.symm : Y →L[ℝ] X).le_opNorm _
  linarith
noncomputable abbrev LocalInverseBound := @theorem_9_24_bound

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
