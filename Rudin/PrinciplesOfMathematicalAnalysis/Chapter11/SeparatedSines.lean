import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Parseval
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.RealModes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory Chapter08 Real
open scoped ComplexConjugate InnerProductSpace
local notation "M" => volume.restrict (Icc (-π) π)
local notation "H" => Lp ℂ 2 M
local notation "N" => definition_11_34_norm
variable {f g : ℝ → ℂ}

def exercise_11_13_sine (n : ℕ) : H := ((√π : ℝ):ℂ) • RealModeVector (some (n,true))
noncomputable abbrev SineClass := @exercise_11_13_sine

theorem exercise_11_13_value (n : ℕ) :
    ∀ᵐ x ∂M, exercise_11_13_sine n x = (sin ((n+1:ℝ)*x) : ℂ) := by
  unfold exercise_11_13_sine
  filter_upwards [Lp.coeFn_smul ((√π:ℝ):ℂ) (RealModeVector (some (n,true))),
    (definition_8_10_values n).2.2] with x a b
  rw [a,Pi.smul_apply,b,smul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast (sqrt_pos.mpr pi_pos).ne')]
noncomputable abbrev SineClassValue := @exercise_11_13_value

theorem exercise_11_13 :
    IsClosed (range exercise_11_13_sine) ∧ Bornology.IsBounded (range exercise_11_13_sine) ∧
    ¬ IsCompact (range exercise_11_13_sine) := by
  have e : Topology.IsClosedEmbedding exercise_11_13_sine := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist (sqrt_pos.mpr pi_pos)
    intro i j h
    let u := RealModeVector (some (i,true))
    let v := RealModeVector (some (j,true))
    have z : ⟪u,v⟫_ℂ = 0 := definition_8_10_real.inner_eq_zero (by simp [h])
    have d : ‖u-v‖^2 = 2 := by
      rw [@norm_sub_sq ℂ,z,show ‖u‖ = 1 from definition_8_10_real.1 _,
        show ‖v‖ = 1 from definition_8_10_real.1 _]
      norm_num
    rw [dist_eq_norm,exercise_11_13_sine,exercise_11_13_sine,← smul_sub,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact le_mul_of_one_le_right (sqrt_nonneg _) (show 1 ≤ ‖u-v‖ by nlinarith [norm_nonneg (u-v)])
  refine ⟨e.isClosed_range,isBounded_iff_forall_norm_le.mpr ⟨√π,?_⟩,fun c => ?_⟩
  · rintro _ ⟨n,rfl⟩
    rw [exercise_11_13_sine,norm_smul,definition_8_10_real.1,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),mul_one]
  · have t := e.isCompact_preimage c
    rw [preimage_range] at t
    exact Set.infinite_univ t.finite_of_discrete
noncomputable abbrev SeparatedSines := @exercise_11_13

theorem exercise_11_14 {X : Type*} [MeasurableSpace X] (u : X → ℂ) :
    Measurable u ↔ ∀ V, IsOpen V → MeasurableSet (u ⁻¹' V) :=
  ⟨fun h _ k => h k.measurableSet,measurable_of_isOpen⟩
noncomputable abbrev ComplexOpenPreimages := @exercise_11_14

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
