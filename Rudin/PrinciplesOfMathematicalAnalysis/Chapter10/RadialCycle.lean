import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RadialForms
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BoundarySquared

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

def helper_first_det (W : Fin k → R (k+1)) : (R (k+1)) →ₗ[ℝ] ℝ where
  toFun z := M id (Fin.cons z W)
  map_add' a b := by simp [helper_minor_column,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by simp [helper_minor_column,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm]
noncomputable abbrev FirstColumnDeterminant := @helper_first_det

theorem helper_first_repeat (W : Fin k → R (k+1)) (j : Fin k) :
    helper_first_det W (W j) = 0 := by
  apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j)
  intro i; simp
noncomputable abbrev RepeatedRadialColumn := @helper_first_repeat

theorem helper_face_det (p : Fin (k+1) → R (k+1)) :
    helper_first_det (fun j : Fin k => p j.succ - p 0) (p 0) = M id p := by
  let q := (Fin.cons (0 : R (k+1)) p : Fin (k+2) → R (k+1))
  let σ := Equiv.swap (0 : Fin (k+2)) 1
  have h := theorem_10_27_reorder q σ id 0 0
  rw [theorem_10_27_minor,theorem_10_27_minor,helper_augmented_det,helper_augmented_det] at h
  have e : (q ∘ σ) 0 = p 0 := by rw [comp_apply,show σ 0 = 1 from Equiv.swap_apply_left _ _]; rfl
  have b : (Matrix.of fun i j : Fin (k+1) =>
      (q ∘ σ) j.succ (id i) - (q ∘ σ) 0 (id i)) =
      Matrix.of fun i j => (Fin.cons (-p 0) (fun l : Fin k => p l.succ - p 0) : Fin (k+1) → R (k+1)) j i := by
    ext i j
    rw [Matrix.of_apply,Matrix.of_apply,e]
    cases j using Fin.cases with
    | zero => simp [σ,q,Fin.succ_zero_eq_one]
    | succ j =>
      rw [comp_apply,show σ j.succ.succ = j.succ.succ from
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by change j.succ.succ ≠ Fin.succ 0; exact fun hq => Fin.succ_ne_zero _ (Fin.succ_inj.mp hq))]
      simp [q]
  rw [b,show σ.sign = -1 from Equiv.Perm.sign_swap (by simp : (0 : Fin (k+2)) ≠ 1)] at h
  simp only [q,Fin.cons_succ,Fin.cons_zero,id_eq,Pi.zero_apply,sub_zero] at h
  change helper_first_det (fun j : Fin k => p j.succ - p 0) (-p 0) =
    (((-1:ℤˣ) : ℤ) : ℝ) * M id p at h
  simpa using h
noncomputable abbrev AffineRadialDeterminant := @helper_face_det

theorem helper_affine_radial (p : Fin (k+1) → R (k+1)) (u : R k) :
    M id (Fin.cons (S p u) (fun i : Fin k => fderiv ℝ (S p) u (vec i))) = M id p := by
  obtain ⟨A,a,b⟩ := definition_10_26_linear p
  have h : HasFDerivAt (S p) A.toContinuousLinearMap u := by
    rw [show S p = fun x => p 0 + A.toContinuousLinearMap x from funext a]
    exact A.toContinuousLinearMap.hasFDerivAt.const_add _
  let W := fun i : Fin k => p i.succ - p 0
  rw [show (fun i : Fin k => fderiv ℝ (S p) u (vec i)) = W by rw [h.fderiv]; exact funext b]
  change helper_first_det W (S p u) = _
  rw [definition_10_26_simplex,map_add,map_sum,helper_face_det]
  rw [Finset.sum_eq_zero,add_zero]
  intro i _
  rw [map_smul,show helper_first_det W (p i.succ - p 0) = 0 from helper_first_repeat W i,smul_zero]
noncomputable abbrev RadialDensityOnFace := @helper_affine_radial

def helper_origin_frame (k : ℕ) : Fin (k+2) → R (k+1) :=
  Fin.cons (-1) fun i => vec i
noncomputable abbrev EnclosingSimplex := @helper_origin_frame
local notation "Y" => helper_origin_frame

theorem helper_standard_frame (k : ℕ) : M id (fun i : Fin (k+1) => (vec i : R (k+1))) = 1 := by
  unfold helper_minor
  rw [show (Matrix.of fun i j : Fin (k+1) => (vec j : R (k+1)) (id i)) = 1 by
    ext; simp [Matrix.one_apply,Pi.single_apply],Matrix.det_one]
noncomputable abbrev CoordinateFrameDeterminant := @helper_standard_frame

theorem helper_frame_face (j : Fin (k+2)) :
    (-1:ℝ)^j.val * M id (Y k ∘ j.succAbove) = 1 := by
  cases j using Fin.cases with
  | zero =>
    simpa [helper_origin_frame,Function.comp_def] using helper_standard_frame k
  | succ j =>
    let U : Fin (k+1) → R (k+1) := fun i => vec i
    let W := U ∘ j.succAbove
    have a : Y k ∘ j.succ.succAbove = Fin.cons (-1) W := by
      funext i
      cases i using Fin.cases <;>
        simp [helper_origin_frame,Fin.succ_succAbove_zero,Fin.succ_succAbove_succ,W,U]
    have h : (1 : R (k+1)) = ∑ i, U i := by
      funext i; simp [Finset.sum_apply,U,Pi.single_apply]
    rw [a,Fin.val_succ,pow_succ]
    change _ * helper_first_det W (-1) = _
    rw [map_neg,h,map_sum,Finset.sum_eq_single j]
    · have e := helper_minor_replace id U j
      change (-1:ℝ)^j.val * helper_first_det W (U j) = M id U at e
      rw [mul_neg_one,neg_mul_neg,e]
      exact helper_standard_frame k
    · intro i _ hi
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
      exact helper_first_repeat W l
    simp
noncomputable abbrev EnclosingSimplexFaceSigns := @helper_frame_face

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
