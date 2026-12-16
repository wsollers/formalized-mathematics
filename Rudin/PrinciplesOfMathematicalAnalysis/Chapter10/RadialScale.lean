import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RecursivePrimitive
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SolidAngle
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Angular
import Mathlib.LinearAlgebra.Matrix.Block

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

theorem helper_minor_radial (I : Fin (k+1) → Fin n) (x : R n) (Y : Fin k → R n)
    (r : ℝ) (b : Fin k → ℝ) :
    M I (Fin.cons (r • x) (fun j => r • Y j + b j • x)) =
      M I (Fin.cons x Y) * r^(k+1) := by
  let a : Fin (k+1) → ℝ := Fin.cons 0 b
  let L := Matrix.of fun i j : Fin (k+1) => (if i = j then r else 0) + if i = 0 then a j else 0
  have l : L.det = r^(k+1) := by
    rw [Matrix.det_of_upperTriangular]
    · have e (i) : L i i = r := by
        cases i using Fin.cases <;> simp [L,a]
      simp [e]
    intro i j h
    change j < i at h
    have u : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) h).ne'
    simp [L,h.ne',u]
  let H := Matrix.of fun i j : Fin (k+1) => (Fin.cons x Y : Fin (k+1) → R n) j (I i)
  unfold helper_minor
  rw [← l,← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply,L,Matrix.of_apply,mul_add,Finset.sum_add_distrib,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases j using Fin.cases <;> simp [a,mul_comm]
noncomputable abbrev RadialShearDeterminant := @helper_minor_radial

theorem exercise_10_23_d (I : Fin (k+1) → Fin n) (x : R n) (Y : Fin k → R n)
    {r : ℝ} (h : 0 < r) (b : Fin k → ℝ) :
    V (ω I) (r • x) (fun j => r • Y j + b j • x) = V (ω I) x Y := by
  have a : P I (r • x) = r^2 * P I x := by
    simp [exercise_10_23_square,mul_pow,Finset.mul_sum]
  unfold exercise_10_23
  rw [helper_contraction_value,helper_contraction_value,helper_minor_radial,
    helper_radial_weight,helper_radial_weight,a,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le,
    mul_pow,mul_inv_rev]
  field_simp
noncomputable abbrev RadialAngularExtensions := @exercise_10_23_d

theorem exercise_10_23_plane :
    definition_10_13 (E (id : Fin 2 → _)) (ω id) example_10_36 := by
  apply helper_value_eq
  intro x h Y
  unfold exercise_10_23
  rw [helper_contraction_value]
  have e := Real.sq_sqrt (show 0 < P id x from h).le
  rw [helper_radial_weight,e]
  conv_rhs =>
    unfold helper_value
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
  simp [exercise_10_23_square,Fin.sum_univ_two,helper_minor,Matrix.det_fin_two,
    Matrix.det_fin_one,example_10_36,div_eq_mul_inv]
  ring
noncomputable abbrev RadialPlaneForm := @exercise_10_23_plane

theorem exercise_10_23_space :
    definition_10_13 (E (id : Fin 3 → _)) (ω id) example_10_37 := by
  apply helper_value_eq
  intro x h Y
  unfold exercise_10_23
  rw [helper_contraction_value]
  have e := Real.sq_sqrt (show 0 < P id x from h).le
  rw [helper_radial_weight,pow_succ,e]
  conv_rhs =>
    unfold helper_value
    rw [helper_cycle_sum (fun I f => f x * M I Y) (by simp)]
  have t : (Fin.cons x Y : Fin 3 → R 3) 2 = Y 1 := rfl
  simp [t,exercise_10_23_square,Fin.sum_univ_three,helper_minor,Matrix.det_fin_three,
    Matrix.det_fin_two,helper_radius,helper_flux,add_assoc,div_eq_mul_inv]
  ring
noncomputable abbrev RadialSpaceForm := @exercise_10_23_space

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
