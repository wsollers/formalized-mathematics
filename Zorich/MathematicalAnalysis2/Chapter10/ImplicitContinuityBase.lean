import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionTheorem

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {p : X × Y} {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}
  {U : Set X} {V : Set Y} {f : X → Y}

-- PDF 118:26. For k = 0 the continuity assumption on F alone
-- does not give continuity of F′ᵧ near p. Supply the base case
-- by comparing the fixed points as in §9.7. In the translated
-- coordinates the same contraction bound holds for every parameter.
theorem implicitContinuousOnSmallBall (data : ImplicitHypotheses p α β F D)
    (first : U ∈ 𝓝 p.1) (maps : MapsTo f U V)
    (subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1)
    (continuous : ContinuousOn F (implicitRectangle p α β)) :
    ∃ r > 0, ball p.1 r ⊆ U ∧ ContinuousOn f (ball p.1 r) := by
  have centered := (p114_l25 data).1.iterationData
  let B := implicitInverse centered
  obtain ⟨γ, positive, _, contracts, _⟩ := formula_10_99 centered
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  obtain ⟨r, radius, near⟩ := Metric.mem_nhds_iff.mp
    (inter_mem first (inter_mem (ball_mem_nhds p.1 positive) (into (ball_mem_nhds p.2 positive))))
  have zero (x : X) (hx : x ∈ ball p.1 r) : F (x, f x) = 0 :=
    (graph x (near hx).1 _ (maps (near hx).1)).mpr rfl
  have small (x : X) (hx : x ∈ ball p.1 r) : f x - p.2 ∈ ball 0 γ := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (near hx).2.2
  have step (x : X) (y : Y) :
      implicitIteration centered (x - p.1) (y - p.2) = y - p.2 - B (F (x,y)) := by
    have shifted : p + (x - p.1, y - p.2) = (x,y) := by ext <;> simp
    rw [implicitIteration, translateImplicit, shifted]
  refine ⟨r, radius, fun _ hx => (near hx).1, ?_⟩
  intro x hx
  have member := subset (show (x, f x) ∈ U ×ˢ V from ⟨(near hx).1, maps (near hx).1⟩)
  have domain : IsOpen (implicitRectangle p α β) := isOpen_ball.prod isOpen_ball
  have regular := continuous.continuousAt (domain.mem_nhds member)
  have slice : ContinuousAt (fun t => F (t, f x)) x :=
    regular.comp (f := fun t => (t,f x)) (continuousAt_id.prodMk continuousAt_const)
  have limit : Tendsto (fun t => ‖B (F (t,f x))‖) (𝓝 x) (𝓝 0) := by
    have tends := (B.continuous.continuousAt.comp (f := fun t => F (t, f x)) slice).norm.tendsto
    simpa only [Function.comp_apply, zero x hx, map_zero, norm_zero] using tends
  apply Metric.continuousWithinAt_iff.mpr
  intro ε pos
  obtain ⟨δ, lower, bound⟩ := Metric.tendsto_nhds_nhds.mp limit (ε / 2) (half_pos pos)
  refine ⟨δ, lower, ?_⟩
  intro t ht close
  have parameter : t - p.1 ∈ ball 0 γ := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (near ht).2.1
  have comparison := contracts _ parameter _ (small t ht) _ (small x hx)
  rw [step, step, zero t ht, map_zero, sub_zero, show f t - p.2 - (f x - p.2 - B (F (t, f x))) =
      f t - f x + B (F (t, f x)) by abel, sub_sub_sub_cancel_right] at comparison
  have triangle := norm_sub_le (f t - f x + B (F (t,f x))) (B (F (t,f x)))
  rw [add_sub_cancel_right] at triangle
  have tiny := bound close
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at tiny
  rw [dist_eq_norm]
  linarith

end Zorich.MathematicalAnalysis2.Chapter10
