import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.RegularContent
import Mathlib.MeasureTheory.Measure.Stieltjes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {A B : Set (R n)}

local notation "I" => definition_11_4
local notation "E" => definition_11_4_elementary
local notation "Box" => helper_box

open Function
open scoped ENNReal

theorem example_11_6_b {α : ℝ → ℝ} (h : Monotone α) :
    let μ := h.stieltjesFunction.measure
    definition_11_5 1 (Measure.pi (fun _ : Fin 1 => μ)) ∧
    (∀ S : Set ℝ, Measure.pi (fun _ : Fin 1 => μ) (Box (fun _ => S)) = μ S) ∧
    ∀ a b : ℝ, a ≤ b →
      μ.real (Ico a b) = leftLim α b - leftLim α a ∧
      μ.real (Icc a b) = rightLim α b - leftLim α a ∧
      μ.real (Ioc a b) = rightLim α b - rightLim α a ∧
      (a < b → μ.real (Ioo a b) = leftLim α b - rightLim α a) := by
  have e (a : ℝ) : leftLim h.stieltjesFunction a = leftLim α a :=
    leftLim_rightLim (h.tendsto_leftLim a)
  refine ⟨helper_measure_regular _,fun S => ?_,fun a b l => ?_⟩
  · simp [helper_box,Measure.pi_pi]
  simp only [measureReal_def,StieltjesFunction.measure_Ico,StieltjesFunction.measure_Icc,
    StieltjesFunction.measure_Ioc,StieltjesFunction.measure_Ioo,e,h.stieltjesFunction_eq]
  exact ⟨ENNReal.toReal_ofReal (sub_nonneg.mpr (h.leftLim l)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h.leftLim_le_rightLim l)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h.rightLim l)),
    fun k => ENNReal.toReal_ofReal (sub_nonneg.mpr (h.rightLim_le_leftLim k))⟩
noncomputable abbrev StieltjesContent := @example_11_6_b

theorem example_11_6_jump :
    ∃ α : ℝ → ℝ, Monotone α ∧ Ioo (0:ℝ) 0 = ∅ ∧ leftLim α 0 - rightLim α 0 = -1 := by
  let f := fun x : ℝ => if x < 0 then (0:ℝ) else 1
  have a : Monotone f := by
    intro x y h
    unfold f; split_ifs <;> linarith
  have l : leftLim f 0 = 0 := by
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_pos (show t < 0 from ht)).symm
  have r : rightLim f 0 = 1 := by
    apply rightLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_neg (show 0 < t from ht).not_gt).symm
  exact ⟨f,a,by simp,by simp [l,r]⟩
noncomputable abbrev DegenerateIntervalJump := @example_11_6_jump

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
