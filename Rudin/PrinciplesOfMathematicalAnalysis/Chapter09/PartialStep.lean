import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Partials
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.ConvexBound
import Mathlib.Analysis.Calculus.ContDiff.WithLp

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

theorem definition_9_20 {f : E n → E m} (hs : IsOpen s) :
    ContDiffOn ℝ 1 f s ↔ DifferentiableOn ℝ f s ∧ ContinuousOn (fderiv ℝ f) s := by
  simpa [contDiffOn_zero] using (contDiffOn_succ_iff_fderiv_of_isOpen
    (𝕜 := ℝ) (n := 0) (f := f) hs)
noncomputable abbrev ContinuousDifferential := @definition_9_20

theorem helper_line_at {p v : E n} {a t : ℝ}
    (h : HasLineDerivAt ℝ g a (p + t • v) v) :
    HasDerivAt (fun r : ℝ => g (p + r • v)) a t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [add_smul, ← add_assoc] using
    hasLineDerivAt_iff_tendsto_slope_zero.mp h
noncomputable abbrev ShiftedLineDerivative := @helper_line_at

theorem theorem_9_21_step (hs : IsOpen s) (hx : x ∈ s) (j : Fin n)
    (d : E n → ℝ) (hd : ∀ z ∈ s, HasLineDerivAt ℝ g (d z) z (vec j))
    (hc : ContinuousOn d s) (p : E n → E n) (cp : Continuous p) (hp : p 0 = x) :
    (fun h : E n => g (p h + h j • vec j) - g (p h) - h j * d x) =o[𝓝 0] id := by
  rw [isLittleO_iff]
  intro ε hε
  let F := fun (h : E n) (t : ℝ) => p h + t • h j • vec j
  have U : ∀ᶠ h in 𝓝 (0 : E n), ∀ t ∈ Icc (0:ℝ) 1,
      F h t ∈ s ∧ ‖d (F h t) - d x‖ < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have T : Tendsto (fun z : E n × ℝ => F z.1 z.2) (𝓝 (0,t)) (𝓝 x) := by
      have C : Continuous (fun z : E n × ℝ => F z.1 z.2) := by unfold F; fun_prop
      simpa [F, hp] using C.tendsto (0,t)
    have L := ((hc.continuousAt (hs.mem_nhds hx)).tendsto.comp T).eventually
      (Metric.ball_mem_nhds _ hε)
    exact (T.eventually (hs.mem_nhds hx)).and (by
      simpa only [Function.comp_def, Metric.mem_ball, dist_eq_norm] using L)
  filter_upwards [U] with h H
  let u := fun t => g (F h t) - t * (h j * d x)
  let w := fun t => h j * d (F h t) - h j * d x
  have D : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (w t) (Icc 0 1) t := by
    intro t ht
    have a := helper_line_at (p := p h) (t := t) ((hd _ (H t ht).1).smul (h j))
    simpa [u, w, F, smul_eq_mul] using!
      (a.sub ((hasDerivAt_id' t).mul_const (h j * d x))).hasDerivWithinAt (s := Icc 0 1)
  have B : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ ε * ‖h‖ := by
    intro t ht
    rw [show w t = h j * (d (F h t) - d x) by unfold w; ring, norm_mul, mul_comm]
    exact mul_le_mul (H t ht).2.le (PiLp.norm_apply_le h j) (norm_nonneg _) hε.le
  have q := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le D B
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [u, F, sub_right_comm] using q
noncomputable abbrev CoordinateStepError := @theorem_9_21_step

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
