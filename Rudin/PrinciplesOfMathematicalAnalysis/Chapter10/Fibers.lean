import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Section
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Stokes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {E : Set (R n)}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "I" => Icc (0:ℝ) 1


variable {f : (R n) → ℝ} {g : (R n) → R n} {p : Fin n}

def theorem_10_38_segment (g : (R n) → R n) (x : R n) (t : ℝ) :=
  g x + t • (x - g x)
noncomputable abbrev LiftedIntegrationPath := @theorem_10_38_segment
local notation "seg" => theorem_10_38_segment

theorem helper_segment_maps (v : Convex ℝ E) (m : MapsTo g E E)
    {x : R n} (hx : x ∈ E) {t : ℝ} (ht : t ∈ I) : seg g x t ∈ E := by
  have a := v (m hx) hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [sub_smul,one_smul] at a
  unfold theorem_10_38_segment
  rw [smul_sub,← add_sub_assoc,add_sub_right_comm]
  exact a
noncomputable abbrev ConvexLiftedPath := @helper_segment_maps

theorem theorem_10_38_direction (h : ∀ x ∈ E, ∀ j > p, fderiv ℝ f x (vec j) = 0)
    {z : R n} (hz : z ∈ E) (w : R n) (b : ∀ i < p, w i = 0) :
    fderiv ℝ f z w = w p * fderiv ℝ f z (vec p) := by
  have t : ∑ i, w i • (vec i : R n) = w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← t]
  rw [map_sum,Finset.sum_eq_single p]
  · rw [map_smul,smul_eq_mul]
  · intro i _ e
    rcases lt_or_gt_of_ne e with l|l
    · simp [b i l]
    simp [h z hz i l]
  simp
noncomputable abbrev VerticalDerivativeReduction := @theorem_10_38_direction

theorem helper_segment_deriv (x : R n) (t : ℝ) :
    HasDerivAt (seg g x) (x - g x) t := by
  simpa only [one_smul] using!
    ((hasDerivAt_id' t).smul_const (x-g x)).const_add (g x)
noncomputable abbrev LiftedPathVelocity := @helper_segment_deriv

theorem theorem_10_38_fiber (o : IsOpen E) (v : Convex ℝ E)
    (c : ContDiffOn ℝ 1 f E) (h : ∀ x ∈ E, ∀ j > p, fderiv ℝ f x (vec j) = 0)
    {x y : R n} (hx : x ∈ E) (hy : y ∈ E) (e : ∀ i ≤ p, x i = y i) : f x = f y := by
  let g : (R n) → R n := fun _ => y
  have w (t : ℝ) (ht : t ∈ I) := helper_segment_maps (g := g) v (fun _ _ => hy) hx ht
  have a : (∫ _ in (0:ℝ)..1, (0:ℝ)) = f (seg g x 1) - f (seg g x 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ seg g x)
    · rw [uIcc_of_le zero_le_one]
      intro t ht
      have z := (((c.contDiffAt (o.mem_nhds (w t ht))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        t (helper_segment_deriv (g := g) x t))
      rw [theorem_10_38_direction h (w t ht) (x - g x) (fun i hi => sub_eq_zero.mpr (e i hi.le)),
        show (x-g x) p = 0 from sub_eq_zero.mpr (e p le_rfl),zero_mul] at z
      exact z
    exact intervalIntegrable_const
  simpa [theorem_10_38_segment,g,sub_eq_zero,eq_comm] using a
noncomputable abbrev ConstantOnProjectionFibers := @theorem_10_38_fiber

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
