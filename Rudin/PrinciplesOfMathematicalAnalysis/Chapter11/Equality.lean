import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Coordinates

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
open scoped InnerProductSpace
local notation "Q" => definition_11_34
local notation "N" => definition_11_34_norm

theorem exercise_11_18 (h : MemLp f 2 μ) (k : MemLp g 2 μ) :
    ‖∫ x, f x * conj (g x) ∂μ‖^2 =
      (∫ x, ‖f x‖^2 ∂μ) * (∫ x, ‖g x‖^2 ∂μ) ↔
    f =ᵐ[μ] 0 ∨ ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c * f x := by
  let u := h.toLp f
  let v := k.toLp g
  have e : ⟪v,u⟫_ℂ = ∫ x, f x * conj (g x) ∂μ := by
    rw [definition_11_39_coeff]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp,k.coeFn_toLp] with x a b
    simp [u,v,a,b]
  have z {w : X → ℂ} (i : MemLp w 2 μ) :
      (∫ x, ‖w x‖^2 ∂μ) = ‖i.toLp w‖^2 := by
    rw [← definition_11_34_norm_bridge i,definition_11_34_norm,Real.sq_sqrt]
    exact integral_nonneg fun x => sq_nonneg _
  have eq : ‖⟪u,v⟫_ℂ‖ = ‖u‖ * ‖v‖ ↔ u = 0 ∨ ∃ c : ℂ, v = c • u :=
    (norm_inner_eq_norm_tfae (𝕜 := ℂ) u v).out 0 2
  rw [← e,z h,z k,← mul_pow,norm_inner_symm,(sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))), eq]
  apply or_congr
  · constructor
    · intro t
      exact h.coeFn_toLp.symm.trans (by rw [show h.toLp f = 0 from t]; exact Lp.coeFn_zero _ _ _)
    · intro t
      exact Lp.ext (h.coeFn_toLp.trans (t.trans (Lp.coeFn_zero _ _ _).symm))
  · apply exists_congr
    intro c
    constructor
    · intro t
      have a := Lp.coeFn_smul c u
      filter_upwards [h.coeFn_toLp,k.coeFn_toLp,a] with x s r p
      change v x = g x at r
      rw [← r,t,p,Pi.smul_apply,smul_eq_mul]
      rw [show u x = f x from s]
    · intro t
      apply Lp.ext
      filter_upwards [h.coeFn_toLp,k.coeFn_toLp,Lp.coeFn_smul c u,t] with x a b e d
      rw [e,Pi.smul_apply,smul_eq_mul,show v x = g x from b,show u x = f x from a,d]
noncomputable abbrev SchwarzEquality := @exercise_11_18

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
