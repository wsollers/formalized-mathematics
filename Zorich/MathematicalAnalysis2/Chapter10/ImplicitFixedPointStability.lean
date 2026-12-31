import Zorich.MathematicalAnalysis2.Chapter10.TopologicalImplicitGraph
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Topology Metric Chapter09

-- Apply §9.7 on a single complete space for all parameters.
-- Both the parameter set and the closed ball carry their induced topologies.
private theorem stableOnParameterSet {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [CompleteSpace Y] {Q : Set X} {c : Y} {r : ℝ} {g : X → Y → Y} {f : X → Y}
    (contracts : ∀ x ∈ Q, ∀ y ∈ closedBall c r, ∀ z ∈ closedBall c r,
      dist (g x y) (g x z) ≤ (1 / 2 : ℝ) * dist y z)
    (moves : ∀ x ∈ Q, dist (g x c) c < r / 2)
    (parameter : ∀ y ∈ closedBall c r, ContinuousOn (fun x => g x y) Q)
    (inside : MapsTo f Q (closedBall c r)) (fixed : ∀ x ∈ Q, g x (f x) = f x) :
    ContinuousOn f Q := by
  let V := closedBall c r
  have invariant (x : Q) (y : V) : g x.val y.val ∈ V := by
    change dist (g x.val y.val) c ≤ r
    apply le_trans (dist_triangle _ (g x.val c) _)
    have close := moves x.val x.property
    have radius : dist y.val c ≤ r := y.property
    have positive : 0 ≤ r := dist_nonneg.trans radius
    have estimate := contracts _ x.property _ y.property c (mem_closedBall_self positive)
    linarith
  let T : Q → V → V := fun x y => ⟨g x.val y.val, invariant x y⟩
  let a : Q → V := fun x => ⟨f x.val, inside x.property⟩
  letI : CompleteSpace V := isClosed_closedBall.isComplete.completeSpace_coe
  have uniform : p052_l49 T :=
    ⟨1 / 2, by norm_num, by norm_num,
      fun x y z => contracts _ x.property _ y.property _ z.property⟩
  have depends (y : V) : Continuous (fun x => T x y) := by
    have h := continuousOn_iff_continuous_restrict.mp (parameter _ y.property)
    exact h.subtype_mk (fun x => invariant x y)
  have points (x : Q) : definition_9_7_1 (T x) (a x) := Subtype.ext (fixed _ x.property)
  have stability : Continuous a := continuous_iff_continuousAt.mpr fun _ =>
    proposition_9_7 uniform (fun y => (depends y).continuousAt) points
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp stability)

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] [CompleteSpace Y]
variable {p : X × Y} {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 122:13–15. Keep the inverse C at the original center.
-- The contraction bound needs continuity of the partial only there.
-- For the parameter dependence of gₓ(y), continuity of F nearby suffices.
theorem exercise_10_7_4_a (data : ImplicitHypotheses p α β F D)
    {W : Set (X × Y)} (around : W ∈ 𝓝 p) (continuous : ContinuousOn F W)
    (_partialContinuous : ContinuousOn (fun q => secondPartialOperator (D q)) W)
    {U : Set X} {V : Set Y} {f : X → Y} (first : U ∈ 𝓝 p.1) (second : V ∈ 𝓝 p.2)
    (_subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1) :
    ∀ᶠ x in 𝓝 p.1, ContinuousAt f x := by
  obtain ⟨C, left, _⟩ := data.invertible
  let g := fun x y => y - C (F (x,y))
  have rectangle : implicitRectangle p α β ∈ 𝓝 p :=
    (isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self data.firstRadius, mem_ball_self data.secondRadius⟩
  have vertical (q : X × Y) (member : q ∈ implicitRectangle p α β) :
      definition_10_3_2 {v | (q.1,v) ∈ implicitRectangle p α β}
        (fun v => F (q.1,v)) q.2 (textbookOperator (secondPartialOperator (D q))) := by
    have slice : {v | (q.1,v) ∈ implicitRectangle p α β} = ball p.2 β := by
      ext v
      exact ⟨fun h => h.2, fun h => ⟨member.1, h⟩⟩
    rw [slice]
    exact data.secondPartial member.1 member.2
  obtain ⟨P, near, R, positive, _, contracts⟩ :=
    topologicalImplicitContraction rectangle vertical data.secondPartialContinuous left
  have openBox := interior_mem_nhds.mpr around
  rw [nhds_prod_eq] at openBox
  obtain ⟨S, parameters, T, values, box⟩ := mem_prod_iff.mp openBox
  obtain ⟨ε, radius, small⟩ := Metric.mem_nhds_iff.mp values
  let r := min R (ε / 2)
  have pos : 0 < r := lt_min positive (half_pos radius)
  have included : closedBall p.2 r ⊆ closedBall p.2 R :=
    closedBall_subset_closedBall (min_le_left _ _)
  have range : closedBall p.2 r ⊆ T :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self radius))).trans small
  have motion : Tendsto (fun x => g x p.2) (𝓝 p.1) (𝓝 p.2) := by
    have h : ContinuousAt (fun x => g x p.2) p.1 :=
      continuousAt_const.sub (C.continuous.continuousAt.comp
        (data.continuous.comp (continuousAt_id.prodMk_nhds continuousAt_const)))
    simpa only [ContinuousAt, g, Prod.mk.eta, data.vanishes, map_zero, sub_zero] using h
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  -- Keep the given graph and the iterates in the same closed ball.
  -- The last inequality ensures that the ball is invariant under gₓ.
  let Q := {x | x ∈ P ∧ x ∈ S ∧ x ∈ U ∧ f x ∈ V ∧
    f x ∈ closedBall p.2 r ∧ dist (g x p.2) p.2 < r / 2}
  have nearby : Q ∈ 𝓝 p.1 := by
    filter_upwards [near, parameters, first, into second, into (closedBall_mem_nhds _ pos),
      motion (ball_mem_nhds _ (half_pos pos))] with x hp hs hu hv hf hm
    exact ⟨hp,hs,hu,hv,hf,hm⟩
  have stable : ContinuousOn f Q := by
    refine stableOnParameterSet (g := g) (c := p.2) (r := r)
      (fun x hx _ hy _ hz => contracts x hx.1 _ (included hy) _ (included hz))
      (fun _ ⟨_,_,_,_,_,move⟩ => move) ?_ (fun _ ⟨_,_,_,_,inside,_⟩ => inside) ?_
    · intro y hy x hx
      have w : W ∈ 𝓝 (x,y) := mem_interior_iff_mem_nhds.mp (box ⟨hx.2.1, range hy⟩)
      have slice : ContinuousAt (fun t => F (t,y)) x :=
        (continuous.continuousAt w).comp (f := fun t => (t,y))
          (continuousAt_id.prodMk_nhds continuousAt_const)
      have h : ContinuousAt (fun t => g t y) x :=
        continuousAt_const.sub (C.continuous.continuousAt.comp slice)
      exact h.continuousWithinAt
    · rintro x ⟨_,_,hu,hv,_⟩
      have zero := (graph x hu _ hv).mpr rfl
      simp [g, zero]
  filter_upwards [interior_mem_nhds.mpr nearby] with x hx
  exact stable.continuousAt (mem_interior_iff_mem_nhds.mp hx)

abbrev ImplicitContinuityByStability := @exercise_10_7_4_a

end Zorich.MathematicalAnalysis2.Chapter10
