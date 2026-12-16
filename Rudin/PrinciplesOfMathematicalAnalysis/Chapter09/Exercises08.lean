import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Gradient
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.PartialStep
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

theorem exercise_9_8 (hs : IsOpen s) (hx : x ∈ s) (hd : DifferentiableOn ℝ g s)
    (h : IsLocalMaxOn g s x) : HasFDerivAt g (0 : E n →L[ℝ] ℝ) x := by
  have l : IsLocalMax g x := h.isLocalMax (hs.mem_nhds hx)
  rw [← l.fderiv_eq_zero]
  exact (hd.differentiableAt (hs.mem_nhds hx)).hasFDerivAt
noncomputable abbrev LocalMaximumDifferential := @exercise_9_8

theorem exercise_9_9 {f : E n → E m} (hs : IsOpen s) (hc : IsConnected s)
    (hd : DifferentiableOn ℝ f s) (hz : ∀ z ∈ s, fderiv ℝ f z = 0)
    {y : E n} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  hs.is_const_of_fderiv_eq_zero hc.isPreconnected hd (fun _ h => hz _ h) hx hy
noncomputable abbrev ConnectedConstant := @exercise_9_9

theorem exercise_9_10 (j : Fin n) (hd : ∀ z ∈ s, HasLineDerivAt ℝ g 0 z (vec j))
    (a : ℝ) (h : ∀ t ∈ Icc (0:ℝ) 1, x + t • a • vec j ∈ s) :
    g (x + a • vec j) = g x := by
  have D : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r : ℝ => g (x + r • a • vec j))
      0 (Icc 0 1) t := by
    intro t ht
    simpa using (helper_line_at (p := x) (t := t)
      ((hd _ (h t ht)).smul a)).hasDerivWithinAt (s := Icc 0 1)
  have q := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le D
    (C := 0) (by simp) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [sub_eq_zero] using q
noncomputable abbrev FirstCoordinateIndependence := @exercise_9_10

theorem exercise_9_10_convex (j : Fin n) (hd : ∀ z ∈ s, HasLineDerivAt ℝ g 0 z (vec j))
    (hc : Convex ℝ s) (a : ℝ) (hx : x ∈ s) (hy : x + a • vec j ∈ s) :
    g (x + a • vec j) = g x := by
  apply exercise_9_10 j hd
  intro t ht
  have h := hc hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa [sub_smul, smul_add, ← add_assoc, sub_add_cancel] using h
noncomputable abbrev ConvexSlice := @exercise_9_10_convex

theorem exercise_9_10_obstruction :
    ∃ (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ), IsOpen U ∧
      (∀ p ∈ U, HasDerivAt (fun r => f (r,p.2)) 0 p.1) ∧
      ((-1,0) ∈ U ∧ (1,0) ∈ U ∧ f (-1,0) ≠ f (1,0)) := by
  refine ⟨{p | p.1 ≠ 0}, fun p => if p.1 < 0 then 0 else 1,
    isOpen_ne_fun continuous_fst continuous_const, ?_, by norm_num⟩
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp) with h|h
  · apply (hasDerivAt_const p.1 (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht using if_pos ht
  · apply (hasDerivAt_const p.1 (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht using if_neg (not_lt.mpr ht.le)
noncomputable abbrev DisconnectedSlice := @exercise_9_10_obstruction

open InnerProductSpace
theorem exercise_9_11 {f : E n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (f * g) x = f x • gradient g x + g x • gradient f x := by
  simp [gradient, fderiv_mul hf hg]
noncomputable abbrev GradientRules := @exercise_9_11

theorem exercise_9_11_inverse (hg : DifferentiableAt ℝ g x) (h : g x ≠ 0) :
    gradient (fun y => (g y)⁻¹) x = (-(g x ^ 2)⁻¹) • gradient g x := by
  have d := (hasDerivAt_inv h).comp_hasFDerivAt x hg.hasFDerivAt
  unfold gradient
  simp only [Function.comp_def] at d
  rw [d.fderiv, map_smul]
noncomputable abbrev GradientInverse := @exercise_9_11_inverse

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
