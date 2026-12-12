import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.ExercisesConvexity
import Mathlib.Algebra.QuadraticDiscriminant

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u v w : ℝ → V} {M N L : ℝ}

theorem exercise_5_15_forward (h : ∀ t > a, HasDerivAt u (v t) t)
    (k : ∀ t > a, HasDerivAt v (w t) t) (B : ∀ t > a, ‖w t‖ ≤ N)
    (U : ∀ t > a, ‖u t‖ ≤ M) (hx : a < x) (hy : 0 < y) :
    y * ‖v x‖ ≤ N*y^2+M := by
  let z := x+2*y
  have hz : x ≤ z := by unfold z; linarith
  have hz' : z ∈ Icc x z := right_mem_Icc.mpr hz
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := z)
    (f := v) (f' := w) (fun t ht => (k t (hx.trans_le ht.1)).hasDerivWithinAt)
    (fun t ht => B t (hx.trans_le ht.1))
  let R := fun t => u t - u x - (t-x) • v x
  have D (t : ℝ) (ht : a < t) : HasDerivAt R (v t - v x) t := by
    simpa using! (((h t ht).sub_const (u x)).sub
      (((hasDerivAt_id' t).sub_const x).smul_const (v x)))
  have Q (t : ℝ) : HasDerivAt (fun r => N/2*(r-x)^2) (N*(t-x)) t := by
    convert! ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul (N/2)) using 1
    ring
  have T := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := R)
    (f' := fun t => v t - v x) (a := x) (b := z)
    (fun t ht => (D t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (D t (hx.trans_le ht.1)).hasDerivWithinAt) (by simp [R]) Q
    (fun t ht => H t (Ico_subset_Icc_self ht)) hz'
  have W := norm_sub_le (u z-u x) (R z)
  rw [show u z-u x-R z = (z-x) • v x by unfold R; abel,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hz)] at W
  have A := (norm_sub_le (u z) (u x)).trans (add_le_add (U z (hx.trans_le hz)) (U x hx))
  dsimp [z] at W T A
  nlinarith

noncomputable abbrev ForwardDerivativeEstimate := @exercise_5_15_forward

theorem exercise_5_15_point (h : ∀ t > a, HasDerivAt u (v t) t)
    (k : ∀ t > a, HasDerivAt v (w t) t) (B : ∀ t > a, ‖w t‖ ≤ N)
    (U : ∀ t > a, ‖u t‖ ≤ M) (hx : a < x) :
    ‖v x‖^2 ≤ 4*M*N := by
  have P (y : ℝ) : 0 ≤ N*(y*y) + (-‖v x‖)*y + M := by
    rcases le_or_gt y 0 with hy|hy
    · have hn := (norm_nonneg _).trans (B x hx)
      have hm := (norm_nonneg _).trans (U x hx)
      exact add_nonneg (add_nonneg (mul_nonneg hn (mul_self_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (norm_nonneg _)) hy)) hm
    nlinarith [exercise_5_15_forward h k B U hx hy]
  have H := discrim_le_zero P
  unfold discrim at H
  nlinarith
noncomputable abbrev PointwiseLandauInequality := @exercise_5_15_point

theorem exercise_5_15 (h : ∀ t > a, HasDerivAt u (v t) t)
    (k : ∀ t > a, HasDerivAt v (w t) t) (B : ∀ t > a, ‖w t‖ ≤ N)
    (U : ∀ t > a, ‖u t‖ ≤ M) (S : IsLUB ((fun t => ‖v t‖) '' Ioi a) L) :
    L^2 ≤ 4*M*N := by
  have hx : a < a+1 := by linarith
  have hn := (norm_nonneg _).trans (B _ hx)
  have hm := (norm_nonneg _).trans (U _ hx)
  have hl : 0 ≤ L := (norm_nonneg (v (a+1))).trans (S.1 ⟨_,hx,rfl⟩)
  apply (Real.le_sqrt hl (by positivity)).mp
  apply S.2
  rintro _ ⟨t,ht,rfl⟩
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (exercise_5_15_point h k B U ht)
noncomputable abbrev LandauInequalityForNormedSpaces := @exercise_5_15

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
