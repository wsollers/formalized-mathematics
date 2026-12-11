import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix1
universe u

abbrev normedAbelianGroup (G : Type u) := NormedAddCommGroup G
abbrev NormedAbelianGroup := normedAbelianGroup
abbrev realNormedLinearSpace (E : Type u) [NormedAddCommGroup E] := NormedSpace ℝ E
abbrev RealNormedLinearSpace := realNormedLinearSpace

theorem normPostulates (G : Type u) [NormedAddCommGroup G] :
    ‖(0 : G)‖ = 0 ∧ (∀ x : G, x ≠ 0 → 0 < ‖x‖) ∧
    (∀ x : G, ‖x‖ = ‖-x‖) ∧ (∀ x y : G, ‖x+y‖ ≤ ‖x‖+‖y‖) :=
  ⟨norm_zero,fun _ h => norm_pos_iff.mpr h,fun x => (norm_neg x).symm,norm_add_le⟩
abbrev NormPostulates := normPostulates

theorem normScalarMultiplication {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : E) : ‖c • x‖ = |c| * ‖x‖ := norm_smul c x
abbrev NormScalarMultiplication := @normScalarMultiplication

theorem normInducedMetric (G : Type u) [NormedAddCommGroup G] :
    (∀ a b : G, dist a b = ‖a-b‖) ∧ (∀ a : G, dist a a = 0) ∧
    (∀ a b : G, a ≠ b → 0 < dist a b) ∧
    (∀ a b : G, dist a b = dist b a) ∧
    (∀ a b c : G, dist a c ≤ dist a b + dist b c) :=
  ⟨dist_eq_norm,dist_self,fun _ _ h => dist_pos.mpr h,dist_comm,dist_triangle⟩
abbrev NormInducedMetric := normInducedMetric

theorem integersNotRealVectorSpace : ¬ Nonempty (Module ℝ ℤ) := by
  rintro ⟨m⟩
  letI := m
  let x : ℤ := (1/2 : ℝ) • (1 : ℤ)
  have hx : (2 : ℝ) • x = (1 : ℤ) := by
    dsimp [x]
    rw [smul_smul]
    norm_num
  rw [two_smul] at hx
  omega
abbrev IntegersNotRealVectorSpace := integersNotRealVectorSpace
end Kaplansky.SetTheoryAndMetricSpaces.Appendix1
