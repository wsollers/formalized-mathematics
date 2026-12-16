import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RadialCycle
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RecursivePrimitive
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SimplexMoment
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Closed

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory Real
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ))
local notation "M" => helper_minor
local notation "V" => helper_value
local notation "d" => definition_10_18
variable {k n : ℕ} {I : Fin (k+1) → Fin n} {x : R n}


local notation "P" => exercise_10_23_square
local notation "E" => exercise_10_23_domain
local notation "C" => helper_radial_contraction
local notation "w" => helper_radial_weight
local notation "ω" => exercise_10_23

local notation "S" => definition_10_26_simplex
local notation "Q" => example_10_4_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral


local notation "Y" => helper_origin_frame
local notation "B" => definition_10_30_boundary
local notation "bd" => definition_10_30_total
local notation "Cint" => definition_10_30_integral

theorem exercise_10_23_full (k : ℕ) :
    E (id : Fin (k+1) → _) = ({0}ᶜ : Set (R (k+1))) := by
  ext x
  constructor
  · intro h e
    rw [show x = 0 from e] at h
    simpa [exercise_10_23_domain,exercise_10_23_square] using h
  intro h
  obtain ⟨i,a⟩ := Function.ne_iff.mp (show x ≠ 0 from h)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero a⟩
noncomputable abbrev FullRadialDomain := @exercise_10_23_full

theorem helper_frame_avoids (j : Fin (k+2)) (u : R k) :
    S (Y k ∘ j.succAbove) u ∈ E (id : Fin (k+1) → _) := by
  rw [exercise_10_23_full]
  intro e
  have h := helper_affine_radial (Y k ∘ j.succAbove) u
  rw [show S (Y k ∘ j.succAbove) u = 0 from e,helper_minor_column] at h
  simp at h
  have z := helper_frame_face j
  rw [← h] at z
  simp at z
noncomputable abbrev EnclosingFaceAvoidsOrigin := @helper_frame_avoids

theorem helper_frame_positive (j : Fin (k+2)) :
    0 < (-1:ℝ)^j.val * F (ω id) (Q k) (S (Y k ∘ j.succAbove)) := by
  let p := Y k ∘ j.succAbove
  have c : ContDiff ℝ 2 (S p) := by unfold definition_10_26_simplex; fun_prop
  have q (u : R k) : 0 < w id (S p u) :=
    inv_pos.mpr (pow_pos (sqrt_pos.mpr (helper_frame_avoids j u)) _)
  have a : Continuous (fun u => w id (S p u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((helper_weight_smooth id).continuousOn.continuousAt
        ((helper_radial_domain_open id).mem_nhds (helper_frame_avoids j u))).comp c.continuous.continuousAt
  rw [definition_10_11_integral,← integral_const_mul]
  suffices e : 0 < ∫ u in Q k, w id (S p u) by
    refine e.trans_eq (setIntegral_congr_fun example_10_4_closed.measurableSet fun u _ => ?_)
    change w id (S p u) = (-1:ℝ)^j.val * ∑ I, ω id I (S p u) * J I (S p) u
    simp only [definition_10_11_matrix _ (c.differentiable (by simp) u)]
    change w id (S p u) = (-1:ℝ)^j.val * V (C id (w id)) (S p u)
      (fun l : Fin k => fderiv ℝ (S p) u (vec l))
    rw [helper_contraction_value,helper_affine_radial,mul_left_comm,helper_frame_face j,mul_one]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun u => (q u).le))
    (a.continuousOn.integrableOn_compact example_10_4_compact)]
  have b : 0 < volume.real (Q k) := by rw [exercise_10_13_volume]; positivity
  exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp b).1
    (measure_mono fun u h => ⟨(q u).ne',h⟩)
noncomputable abbrev PositiveRadialFaceFlux := @helper_frame_positive

theorem exercise_10_23_c (k : ℕ) :
    ¬definition_10_34 (E (id : Fin (k+2) → _)) (ω id) := by
  intro h
  let T := S (Y (k+1))
  have s : definition_10_30_chain (E id) (B T) := by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    dsimp only [T]
    rw [definition_10_30_restrict]
    refine ⟨helper_radial_domain_open _,fun u _ => helper_frame_avoids j u,fun _ _ => ?_⟩
    unfold definition_10_26_simplex; fun_prop
  have a := remarks_10_35_cycle s h (by
    intro A _
    have b := exercise_10_16_chain [(1,T)] (fun g => F A (Q k) g)
    have e : bd [(1,T)] = B T := by simp [definition_10_30_total]
    rw [e] at b
    exact b)
  have p : 0 < Cint (B T) (ω id) := by
    unfold definition_10_30_integral definition_10_30_boundary
    rw [List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro j _
    dsimp only [T,comp_apply]
    rw [definition_10_30_restrict]
    change 0 < (((-1:ℤ)^j.val : ℤ) : ℝ) * _
    push_cast
    exact helper_frame_positive j
  exact p.ne' a
noncomputable abbrev RadialAngularNonexact := @exercise_10_23_c

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
