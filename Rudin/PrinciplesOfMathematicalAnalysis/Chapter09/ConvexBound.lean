import Mathlib.Analysis.Calculus.MeanValue

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V} {A B : V →L[ℝ] W}

theorem theorem_9_19 {s : Set V} (hs : Convex ℝ s) (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    {M : ℝ} (h : ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ M) {a b : V} (ha : a ∈ s) (hb : b ∈ s) :
    ‖f b - f a‖ ≤ M * ‖b - a‖ := hs.norm_image_sub_le_of_norm_fderiv_le hf h ha hb
noncomputable abbrev ConvexDerivativeBound := @theorem_9_19

theorem corollary_9_19 {s : Set V} (hs : Convex ℝ s) (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ s, fderiv ℝ f z = 0) {a b : V} (ha : a ∈ s) (hb : b ∈ s) : f b = f a := by
  simpa [sub_eq_zero] using theorem_9_19 hs hf (M := 0) (fun z hz => by simp [h z hz]) ha hb
noncomputable abbrev ConvexConstant := @corollary_9_19

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
