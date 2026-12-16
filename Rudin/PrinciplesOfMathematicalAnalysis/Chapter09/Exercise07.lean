import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.PartialSum

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

theorem exercise_9_7 (hs : IsOpen s) (d : Fin n → E n → ℝ)
    (hd : ∀ j z, z ∈ s → HasLineDerivAt ℝ g (d j z) z (vec j))
    (hb : ∀ j, ∃ M : ℝ, ∀ z ∈ s, ‖d j z‖ ≤ M) : ContinuousOn g s := by
  intro x hx
  suffices H : ∀ I : Finset (Fin n),
      Tendsto (fun h : E n => g (x + ∑ j ∈ I, h j • vec j)) (𝓝 0) (𝓝 (g x)) by
    have T : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_id.tendsto x).sub_const x
    have L := (H Finset.univ).comp T
    exact ContinuousAt.continuousWithinAt (by
      simpa [Function.comp_def, definition_9_1_standard, ContinuousAt] using L)
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    let p := fun h : E n => x + ∑ k ∈ I, h k • vec k
    let F := fun (h : E n) (t : ℝ) => p h + t • h j • vec j
    have U : ∀ᶠ h in 𝓝 (0 : E n), ∀ t ∈ Icc (0:ℝ) 1, F h t ∈ s := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t _
      have C : Continuous (fun z : E n × ℝ => F z.1 z.2) := by unfold F p; fun_prop
      exact (C.tendsto (0,t)).eventually (hs.mem_nhds (by simpa [F,p]))
    obtain ⟨M,hM⟩ := hb j
    have L : Tendsto (fun h => g (F h 1) - g (p h)) (𝓝 0) (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun h : E n => ‖h‖ * M) (𝓝 0) (𝓝 0) by
        simpa using (continuous_norm.tendsto (0 : E n)).mul_const M)
      filter_upwards [U] with h H
      have D : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun r => g (F h r))
          (h j • d j (F h t)) (Icc 0 1) t :=
        fun t ht => (helper_line_at (p := p h) (t := t)
          ((hd j _ (H t ht)).smul (h j))).hasDerivWithinAt
      have B : ∀ t ∈ Icc (0:ℝ) 1, ‖h j • d j (F h t)‖ ≤ ‖h‖ * M := by
        intro t ht
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le h j) (hM _ (H t ht)) (norm_nonneg _) (norm_nonneg _)
      simpa [F] using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le D B
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [F, p, Finset.sum_insert hj, add_comm ( _ • vec j), ← add_assoc] using L.add ih
noncomputable abbrev BoundedPartialContinuity := @exercise_9_7

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
