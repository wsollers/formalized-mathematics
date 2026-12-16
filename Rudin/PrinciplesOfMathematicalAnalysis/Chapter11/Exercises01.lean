import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Indefinite
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}
open scoped NNReal
variable [MeasurableSpace X] {μ : Measure X} {f g : X → EReal}

local notation "L" => definition_11_22_integrable
local notation "J" => definition_11_22
local notation "D" => definition_11_22_defined

theorem exercise_11_1 {u : X → ℝ≥0∞} (m : Measurable u) (z : (∫⁻ x, u x ∂μ) = 0) :
    u =ᵐ[μ] 0 := (lintegral_eq_zero_iff m).mp z
noncomputable abbrev NonnegativeZeroIntegral := @exercise_11_1

theorem exercise_11_2 (m : Measurable f)
    (z : ∀ A, MeasurableSet A → J (μ.restrict A) f = 0) : f =ᵐ[μ] 0 := by
  have e := z univ MeasurableSet.univ
  rw [Measure.restrict_univ,definition_11_22] at e
  have n : (∫⁻ x, (-f x).toENNReal ∂μ) ≠ ∞ := by
    intro h
    simp [h] at e
  have p : (∫⁻ x, (f x).toENNReal ∂μ) ≠ ∞ := by
    intro h
    rw [h,← EReal.coe_ennreal_toReal n] at e
    simp at e
  obtain ⟨_,u,i,a⟩ := definition_11_22_bridge.mp (show L μ f from ⟨m,p,n⟩)
  have b := i.ae_eq_zero_of_forall_setIntegral_eq_zero fun A h _ => by
    have t := z A h
    rw [helper_signed_real i.integrableOn (ae_restrict_of_ae a)] at t
    exact_mod_cast t
  filter_upwards [a,b] with x t s
  simp [t,s]
noncomputable abbrev ZeroOnSubsets := @exercise_11_2

theorem exercise_11_3 {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {v : ℕ → X → Y} (m : ∀ n, Measurable (v n)) :
    MeasurableSet {x | ∃ y, Tendsto (fun n => v n x) atTop (𝓝 y)} :=
  measurableSet_exists_tendsto m
noncomputable abbrev MeasurableConvergenceSet := @exercise_11_3

theorem exercise_11_4 {K : Type*} [RCLike K] {v w : X → K} (i : Integrable v μ)
    (m : Measurable w) {c : ℝ} (h : ∀ x, ‖w x‖ ≤ c) :
    Integrable (fun x => v x * w x) μ :=
  i.mul_bdd m.aestronglyMeasurable (Eventually.of_forall h)
noncomputable abbrev BoundedMultiplier := @exercise_11_4

def exercise_11_5_half (n : ℕ) := if n % 2 = 0 then Ioc (1/2:ℝ) 1 else Ico (0:ℝ) (1/2)
noncomputable abbrev AlternatingIntervals := @exercise_11_5_half

theorem exercise_11_5 :
    let v := fun n => (exercise_11_5_half n).indicator (fun _ => (1:ℝ≥0∞))
    (∀ x ∈ Icc (0:ℝ) 1, liminf (fun n => v n x) atTop = 0) ∧
    ∀ n, (∫⁻ x in Icc (0:ℝ) 1, v n x) = 1/2 := by
  intro v
  constructor
  · intro x hx
    rw [liminf_eq_iSup_iInf_of_nat]
    apply le_antisymm _ bot_le
    apply iSup_le
    intro n
    rcases le_total x (1/2) with l|l
    · apply iInf₂_le_of_le (2*n) (by omega)
      unfold v exercise_11_5_half
      rw [if_pos (by omega),indicator_of_notMem (fun h => l.not_gt h.1)]
      exact le_rfl
    · apply iInf₂_le_of_le (2*n+1) (by omega)
      unfold v exercise_11_5_half
      rw [if_neg (by omega),indicator_of_notMem (fun h => l.not_gt h.2)]
      exact le_rfl
  · intro n
    have m : MeasurableSet (exercise_11_5_half n) := by
      unfold exercise_11_5_half; split;exact measurableSet_Ioc;exact measurableSet_Ico
    have h : exercise_11_5_half n ⊆ Icc (0:ℝ) 1 := by
      unfold exercise_11_5_half
      split <;> intro x hx <;> simp only [mem_Ioc,mem_Ico,mem_Icc] at * <;> constructor <;> linarith
    rw [show (∫⁻ x in Icc (0:ℝ) 1, v n x) = _ from theorem_11_24_characteristic m _,
      inter_eq_self_of_subset_right h]
    unfold exercise_11_5_half
    split <;> rw [← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos (by norm_num)] <;> norm_num
noncomputable abbrev AlternatingHalves := @exercise_11_5

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
