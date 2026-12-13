import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Density
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem remark_6_18 {ρ : ℝ → ℝ} (h : MonotoneOn α (Icc 0 1))
    (C : ContinuousOn α (Icc 0 1)) (D : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt α (ρ t) t)
    (k : ContinuousOn ρ (Icc 0 1)) :
    RSIntegrable (fun t => t^2) α 0 1 ∧
    RSIntegral (fun t => t^2) α 0 1 = RiemannIntegral (fun t => t^2*ρ t) 0 1 := by
  have H := theorem_6_8 zero_le_one h (show ContinuousOn (fun t : ℝ => t^2) _ by fun_prop)
  exact ⟨H,(theorem_6_17 h C D (theorem_6_8 zero_le_one (monotone_id.monotoneOn _) k) H.2.2.1).2⟩
noncomputable abbrev ContinuousDensityMomentOfInertia := @remark_6_18

theorem remark_6_18_masses {w s : ℕ → ℝ} (p : ∀ i, 0 ≤ w i) (S : Summable w)
    (h : ∀ i, s i ∈ Ioo (0:ℝ) 1) :
    HasSum (fun i => (s i)^2*w i) (RSIntegral (fun t => t^2) (AtomicMass w s) 0 1) := by
  simpa only [mul_comm] using (theorem_6_16 zero_le_one p S h
    (show ContinuousOn (fun t : ℝ => t^2) (Icc 0 1) by fun_prop)).2.2.2.2
noncomputable abbrev AtomicMomentOfInertia := @remark_6_18_masses

theorem remark_6_18_corner :
    ∃ α : ℝ → ℝ, Continuous α ∧ Monotone α ∧ ¬DifferentiableAt ℝ α (1/2) ∧
      RSIntegrable (fun t => t^2) α 0 1 := by
  let u := fun t : ℝ => max (t-1/2) 0
  have C : Continuous u := by unfold u; fun_prop
  have M : Monotone u := fun _ _ h => max_le_max (sub_le_sub_right h _) le_rfl
  refine ⟨u,C,M,?_,theorem_6_8 zero_le_one (M.monotoneOn _) (by fun_prop)⟩
  intro h
  have D : DifferentiableAt ℝ (fun t : ℝ => t+1/2) 0 := by fun_prop
  have h0 : DifferentiableAt ℝ u ((fun t : ℝ => t+1/2) 0) := by simpa using h
  have H := h0.comp (0:ℝ) D
  apply not_differentiableAt_abs_zero
  convert! (H.const_mul 2).sub (differentiableAt_id (𝕜 := ℝ) (x := (0:ℝ))) using 1
  funext t
  simp only [Function.comp_apply,u,add_sub_cancel_right,Pi.sub_apply,id_eq]
  rcases le_total t 0 with e|e
  · rw [max_eq_right e,abs_of_nonpos e]; ring
  rw [max_eq_left e,abs_of_nonneg e]; ring
noncomputable abbrev ContinuousMassWithCorner := @remark_6_18_corner

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
