import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section

namespace Lang.IntroductionToDifferentiableManifolds.Chapter10

open Metric
open scoped Real

theorem theorem_4_1_circle {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    (∮ z in C(c, R), (z - c)⁻¹ • f z) = (2 * π * Complex.I : ℂ) • f c :=
  hf.circleIntegral_sub_inv_smul (mem_ball_self hr)
abbrev CauchyAtCenter := @theorem_4_1_circle

end Lang.IntroductionToDifferentiableManifolds.Chapter10
