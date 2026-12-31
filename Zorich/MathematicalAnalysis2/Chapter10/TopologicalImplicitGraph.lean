import Zorich.MathematicalAnalysis2.Chapter10.TopologicalImplicitContraction
import Zorich.MathematicalAnalysis2.Chapter09.Contractions
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitDerivativeBound
import Mathlib.Tactic.Linarith

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Topology Metric Chapter09

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [CompleteSpace Y]

-- Steps 4 and 5. For a fixed parameter a sufficiently small motion of
-- the center puts the image of the closed ball inside the open one.
private theorem fixedPointNearCenter {g : Y → Y} {c : Y} {r : ℝ}
    (radius : 0 < r) (movesLittle : dist (g c) c < r / 2)
    (contracts : ∀ y ∈ closedBall c r, ∀ z ∈ closedBall c r,
      dist (g y) (g z) ≤ (1 / 2 : ℝ) * dist y z) :
    ∃ y ∈ ball c r, g y = y ∧ ∀ z ∈ closedBall c r, g z = z → z = y := by
  let V := closedBall c r
  have inside : MapsTo g V (ball c r) := by
    intro y hy
    apply lt_of_le_of_lt (dist_triangle _ (g c) _)
    have bound := contracts y hy c (mem_closedBall_self radius.le)
    have distance : dist y c ≤ r := hy
    linarith
  have invariant : MapsTo g V V := fun _ hy => ball_subset_closedBall (inside hy)
  let T := invariant.restrict g V V
  letI : Nonempty V := ⟨⟨c, mem_closedBall_self radius.le⟩⟩
  letI : CompleteSpace V := isClosed_closedBall.isComplete.completeSpace_coe
  have contraction : p051_l26 T (1 / 2) :=
    ⟨by norm_num, by norm_num, fun y z => contracts _ y.property _ z.property⟩
  obtain ⟨y, fixed, unique, _⟩ := theorem_9_7_corrected contraction
  have equation : g y.val = y.val := congrArg Subtype.val (show T y = y from fixed)
  have inner := inside y.property
  rw [equation] at inner
  refine ⟨y.val, inner, equation, ?_⟩
  intro z hz same
  exact congrArg Subtype.val (unique ⟨z,hz⟩ (Subtype.ext same))

-- Only neighborhoods in X occur. Shrinking the radius and using
-- uniqueness on the original ball proves continuity at x₀.
theorem fixedPointsWithTopologicalParameter {x₀ : X} {y₀ : Y} {r : ℝ} {P : Set X}
    (g : X → Y → Y) (parameters : P ∈ 𝓝 x₀) (radius : 0 < r)
    (center : g x₀ y₀ = y₀) (continuous : ContinuousAt (fun x => g x y₀) x₀)
    (contracts : ∀ x ∈ P, ∀ y ∈ closedBall y₀ r, ∀ z ∈ closedBall y₀ r,
      dist (g x y) (g x z) ≤ (1 / 2 : ℝ) * dist y z) :
    ∃ U ∈ 𝓝 x₀, U ⊆ P ∧ ∃ f : X → Y, MapsTo f U (ball y₀ r) ∧
      (∀ x ∈ U, ∀ y ∈ ball y₀ r, g x y = y ↔ y = f x) ∧
      y₀ = f x₀ ∧ ContinuousAt f x₀ := by
  let neighborhood := fun ε : ℝ => P ∩ {x | dist (g x y₀) y₀ < ε / 2}
  have near (ε : ℝ) (positive : 0 < ε) : neighborhood ε ∈ 𝓝 x₀ := by
    have tends : Tendsto (fun x => g x y₀) (𝓝 x₀) (𝓝 y₀) := by
      conv_rhs => rw [center.symm]
      exact continuous
    exact inter_mem parameters (tends (ball_mem_nhds _ (half_pos positive)))
  have points (x : X) (hx : x ∈ neighborhood r) :=
    fixedPointNearCenter radius hx.2 (contracts x hx.1)
  letI : Nonempty Y := ⟨y₀⟩
  choose! f inside fixed unique using points
  have through : y₀ = f x₀ := unique _ (mem_of_mem_nhds (near r radius))
    _ (mem_closedBall_self radius.le) center
  refine ⟨neighborhood r, near r radius, inter_subset_left, f, fun x hx => inside x hx,
    ?_, through, ?_⟩
  · intro x hx y hy
    exact ⟨unique x hx y (ball_subset_closedBall hy), fun same => same.symm ▸ fixed x hx⟩
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  have smaller := min_le_right ε r
  have included := closedBall_subset_closedBall (x := y₀) smaller
  filter_upwards [near r radius, near (min ε r) (lt_min positive radius)] with x hx small
  obtain ⟨y, close, equation, _⟩ :=
    fixedPointNearCenter (g := g x) (c := y₀) (lt_min positive radius) small.2
      (fun u hu v hv => contracts x hx.1 u (included hu) v (included hv))
  have same := unique x hx y (included (ball_subset_closedBall close)) equation
  rw [← through, ← same]
  exact lt_of_lt_of_le close (min_le_left _ _)

section ParameterTheorem

variable {K : Type*} [RCLike K] {E Z : Type*} [NormedAddCommGroup E]
  [NormedSpace K E] [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace K Z]

-- PDF 121:78–79. Of the total derivative in the printed hypothesis 3
-- only the restriction to the dependent variable enters Steps 2–5.
-- State this restriction on each slice, which is meaningful for any X.
theorem exercise_10_7_2_b {p : X × E} {W : Set (X × E)} {F : X × E → Z}
    {B : X × E → E →L[K] Z} (around : W ∈ 𝓝 p)
    (zero : F p = 0) (continuous : ContinuousAt F p)
    (vertical : ∀ q ∈ W, definition_10_3_2 {v | (q.1,v) ∈ W}
      (fun v => F (q.1,v)) q.2 (textbookOperator (B q)))
    (field : ContinuousAt B p) (regular : B p ∈ invertibleOperators K E Z) :
    ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ f : X → E,
      MapsTo f U V ∧ U ×ˢ V ⊆ W ∧
      (∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x) ∧
      p.2 = f p.1 ∧ ContinuousAt f p.1 := by
  obtain ⟨C, left, right⟩ := regular
  let g := fun x y => y - C (F (x,y))
  have equivalent (x : X) (y : E) : F (x,y) = 0 ↔ g x y = y := by
    unfold g
    rw [sub_eq_self, ← map_zero C, right.injective.eq_iff]
  have center : g p.1 p.2 = p.2 := (equivalent _ _).mp zero
  have moves : ContinuousAt (fun x => g x p.2) p.1 :=
    continuousAt_const.sub (C.continuous.continuousAt.comp
      (continuous.comp (continuousAt_id.prodMk_nhds continuousAt_const)))
  obtain ⟨P, parameters, r, radius, box, contracts⟩ :=
    topologicalImplicitContraction around vertical field left
  obtain ⟨U, near, subset, f, maps, fixed, value, limit⟩ :=
    fixedPointsWithTopologicalParameter g parameters radius center moves contracts
  refine ⟨U, near, ball p.2 r, ball_mem_nhds _ radius, f, maps, ?_, ?_, value, limit⟩
  · exact fun _ hq => box ⟨subset hq.1, ball_subset_closedBall hq.2⟩
  · intro x hx y hy
    exact (equivalent x y).trans (fixed x hx y hy)

abbrev ImplicitFunctionWithTopologicalParameter := @exercise_10_7_2_b

-- Check that the original full derivative hypothesis supplies
-- exactly the slice data used above when the parameter is normed.
theorem implicitGraphByRestrictingToSlices {A : Type*}
    [NormedAddCommGroup A] [NormedSpace K A] {p : A × E} {α β : ℝ}
    {F : A × E → Z} {D : A × E → (A × E) →L[K] Z}
    (data : ImplicitHypotheses p α β F D) : ImplicitGraph p α β F := by
  have around : implicitRectangle p α β ∈ 𝓝 p :=
    (isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self data.firstRadius, mem_ball_self data.secondRadius⟩
  apply exercise_10_7_2_b around data.vanishes data.continuous _
    data.secondPartialContinuous data.invertible
  intro q member
  have slice : {v | (q.1,v) ∈ implicitRectangle p α β} = ball p.2 β := by
    ext v
    exact ⟨fun h => h.2, fun h => ⟨member.1, h⟩⟩
  rw [slice]
  exact data.secondPartial member.1 member.2

end ParameterTheorem
end Zorich.MathematicalAnalysis2.Chapter10
