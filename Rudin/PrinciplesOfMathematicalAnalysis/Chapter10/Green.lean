import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.VolumeElement
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Exact

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

local notation "bd" => definition_10_31_union
local notation "Cint" => definition_10_30_integral
local notation "d" => definition_10_18
variable {E : Set (R 2)} {t : List ((R 2) → R 2)}

def helper_green (α β : (R 2) → ℝ) (I : Fin 1 → Fin 2) :=
  if I 0 = 0 then α else β
noncomputable abbrev GreenForm := @helper_green

theorem theorem_10_45_differential (α β : (R 2) → ℝ) (x : R 2) :
    (∑ I, d (helper_green α β) I x * J I id x) =
      fderiv ℝ β x (vec 0) - fderiv ℝ α x (vec 1) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm,Fintype.sum_prod_type]
  change (∑ i : Fin 2, ∑ j : Fin 2, d (helper_green α β) ![i,j] x * J ![i,j] id x) = _
  simp [Fin.sum_univ_two,helper_partial_pair,definition_10_11_matrix _ differentiableAt_id,
    Matrix.det_fin_two,Pi.single_apply,sub_eq_add_neg,helper_green]
noncomputable abbrev GreenDifferential := @theorem_10_45_differential

theorem theorem_10_45 (o : IsOpen E) (h : helper_decomposition E t)
    {α β : (R 2) → ℝ} (a : ContDiffOn ℝ 1 α E) (b : ContDiffOn ℝ 1 β E) :
    Cint (bd t) (helper_green α β) =
      ∫ x in helper_region t, fderiv ℝ β x (vec 0) - fderiv ℝ α x (vec 1) := by
  refine helper_region_stokes h o ?_ ?_ (fun x _ => theorem_10_45_differential α β x)
  · intro I
    unfold helper_green; split <;> assumption
  exact ((b.continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const).sub
    ((a.continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const)
noncomputable abbrev GreenTheorem := @theorem_10_45

theorem theorem_10_45_area (o : IsOpen E) (h : helper_decomposition E t) :
    (1/2:ℝ) * Cint (bd t) (helper_green (fun x => -x 1) (fun x => x 0)) =
      volume.real (helper_region t) := by
  rw [theorem_10_45 o h (by fun_prop) (by fun_prop)]
  have p (i : Fin 2) (x : R 2) : HasFDerivAt (fun y : R 2 => y i)
      (ContinuousLinearMap.proj i) x := (ContinuousLinearMap.proj i : (R 2) →L[ℝ] ℝ).hasFDerivAt
  simp [(p 0 _).fderiv,(p 1 _).fderiv]
  ring
noncomputable abbrev SymmetricAreaIntegral := @theorem_10_45_area

theorem theorem_10_45_area_x (o : IsOpen E) (h : helper_decomposition E t) :
    Cint (bd t) (helper_green 0 (fun x => x 0)) = volume.real (helper_region t) := by
  rw [theorem_10_45 (α := 0) o h contDiffOn_const (by fun_prop)]
  have p (x : R 2) : HasFDerivAt (fun y : R 2 => y 0)
      (ContinuousLinearMap.proj 0) x := (ContinuousLinearMap.proj 0 : (R 2) →L[ℝ] ℝ).hasFDerivAt
  simp [(p _).fderiv]
noncomputable abbrev FirstCoordinateAreaIntegral := @theorem_10_45_area_x

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
