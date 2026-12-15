import Zorich.MathematicalAnalysis1.Chapter07.Iterated
import Mathlib.Analysis.Oscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.ContinuousMap.Basic

namespace Zorich.MathematicalAnalysis1.Chapter07
noncomputable section
open Set Filter Topology Bornology
variable {m n k : ℕ} {a : Point m} {E F : Set (Point m)}
  {f : Point m → Point n} {g h : Point m → ℝ}

-- 441:6-31 definition RelativeVectorContinuity | At a domain point test open target neighborhoods against relative open neighborhoods.
theorem definition_7_2_6 (_ : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ V, definition_7_1_4 (f a) V → ∃ U, definition_7_1_4 a U ∧ f '' (E ∩ U) ⊆ V := by
  rw [ContinuousWithinAt,(p438_l42 E a).tendsto_left_iff]
  constructor
  · intro t V v
    obtain ⟨U,u,s⟩ := t V (v.1.mem_nhds v.2)
    exact ⟨U,u,s.image_subset⟩
  intro t V v
  obtain ⟨W,s,o,w⟩ := mem_nhds_iff.mp v
  obtain ⟨U,u,h⟩ := t W ⟨o,w⟩
  exact ⟨U,u,Set.mapsTo_iff_image_subset.mpr (h.trans s)⟩

-- 441:32-49 claim RelativeVectorPrecision | At the center the image is fixed, so the source inequality need not be punctured.
theorem p441_l32 (_ : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, dist x a < δ → dist (f x) (f a) < ε :=
  Metric.continuousWithinAt_iff

-- 441:50-59 claim ContinuityByDeletedLimit | At accumulation points the deleted limit must equal the assigned value.
theorem p441_l50 (_ : a ∈ E) (_ : AccPt a (𝓟 E)) :
    ContinuousWithinAt f E a ↔ Tendsto f (𝓝[E \ {a}] a) (𝓝 (f a)) :=
  continuousWithinAt_sdiff_self.symm

-- 441:60-62 claim IsolatedVectorValue | Every map is relatively continuous at an isolated domain point.
theorem p441_l60 (_ : a ∈ E) (h : ¬ AccPt a (𝓟 E)) : ContinuousWithinAt f E a :=
  continuousWithinAt_of_not_accPt h

-- 441:63-81 claim ContinuousComponents | Relative continuity is tested on coordinates of the output, not separately on input variables.
theorem p441_l63 {X : Type*} [TopologicalSpace X] {u : X → Point n} {S : Set X} {x : X} :
    ContinuousWithinAt u S x ↔ ∀ i, ContinuousWithinAt (fun t => u t i) S x :=
  p437_l29

-- 441:82-93 claim IntervalPath | On an interval the component definition of a path is equivalent to continuity of the whole vector map.
theorem p441_l82 (I : Set ℝ) (u : ℝ → Point n) :
    (OrdConnected I ∧ ∀ i, ContinuousOn (fun t => u t i) I) ↔
    (OrdConnected I ∧ ContinuousOn u I) := by
  exact and_congr_right fun _ => ⟨fun c t ht => p441_l63.mpr fun i => c i t ht,
    fun c i t ht => p441_l63.mp (c t ht) i⟩

-- 442:4-14 definition EuclideanPointOscillation | The right limit of widths on relative balls exists and is the extended oscillation within the domain.
theorem definition_7_2_7 (f : Point m → Point n) (ha : a ∈ E) :
    Tendsto (fun r => definition_7_2_5 f (E ∩ Metric.ball a r)) (𝓝[>] 0)
      (𝓝 (oscillationWithin f E a)) := by
  refine tendsto_order.2 ⟨fun b h => ?_,fun b h => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply h.trans_le
    refine biInf_le Metric.ediam (show f '' (E ∩ Metric.ball a r) ∈ (𝓝[E] a).map f from ?_)
    apply mem_map.mpr
    rw [inter_comm E]
    exact Metric.mem_nhdsWithin_iff.mpr ⟨r,hr,subset_preimage_image _ _⟩
  simp only [oscillationWithin,iInf_lt_iff] at h
  obtain ⟨S,s,u⟩ := h
  obtain ⟨r,p,t⟩ := Metric.mem_nhdsWithin_iff.mp (mem_map.mp s)
  filter_upwards [Ioo_mem_nhdsGT p] with q hq
  exact (Metric.ediam_mono (image_subset_iff.mpr (fun x hx =>
    t ⟨Metric.ball_subset_ball hq.2.le hx.2,hx.1⟩))).trans_lt u

-- 442:18-20 property LocalZeroOscillation | Oscillation vanishes precisely at points of relative continuity.
theorem local_7_2_a (ha : a ∈ E) : ContinuousWithinAt f E a ↔ oscillationWithin f E a = 0 :=
  (OscillationWithin.eq_zero_iff_continuousWithinAt f ha).symm

-- 442:21-22 property LocalBoundedness | Some relative open neighborhood has bounded image.
theorem local_7_2_b (ha : a ∈ E) (c : ContinuousWithinAt f E a) :
    ∃ U, definition_7_1_4 a U ∧ IsBounded (f '' (E ∩ U)) := by
  obtain ⟨U,h,s⟩ := (definition_7_2_6 ha).mp c _ (p432_l60 (f a) zero_lt_one)
  exact ⟨U,h,Metric.isBounded_ball.subset s⟩

-- 442:23-26 property EuclideanLocalComposition | The inner function maps its domain into the outer domain, including the specified base point.
theorem local_7_2_c {Y : Set (Point n)} {u : Point n → Point k} {y : Point n}
    (ha : a ∈ E) (s : MapsTo f E Y) (e : f a = y) (c : ContinuousWithinAt f E a)
    (d : ContinuousWithinAt u Y y) : y ∈ Y ∧ ContinuousWithinAt (u ∘ f) E a := by
  subst y
  exact ⟨s ha,d.comp c s⟩

-- 442:28-30 property LocalSign | Both strict signs persist on a relative open neighborhood.
theorem local_7_2_d (_ : a ∈ E) (c : ContinuousWithinAt g E a) :
    (0 < g a → ∃ U, definition_7_1_4 a U ∧ ∀ x ∈ E ∩ U, 0 < g x) ∧
    (g a < 0 → ∃ U, definition_7_1_4 a U ∧ ∀ x ∈ E ∩ U, g x < 0) :=
  ⟨fun p => (p438_l42 E a).eventually_iff.mp (c.tendsto.eventually (Ioi_mem_nhds p)),
   fun p => (p438_l42 E a).eventually_iff.mp (c.tendsto.eventually (Iio_mem_nhds p))⟩

-- 442:31-35 property LocalArithmetic | Real linear combinations, products and quotients with nowhere-zero denominator on E.
theorem local_7_2_e (ha : a ∈ E) (c : ContinuousWithinAt g E a) (d : ContinuousWithinAt h E a) :
    (∀ α β : ℝ, ContinuousWithinAt (fun x => α*g x + β*h x) E a) ∧
    ContinuousWithinAt (fun x => g x * h x) E a ∧
    ((∀ x ∈ E, h x ≠ 0) → ContinuousWithinAt (fun x => g x / h x) E a) :=
  ⟨fun _ _ => (continuousWithinAt_const.mul c).add (continuousWithinAt_const.mul d),
    c.mul d,fun h => c.div d (h a ha)⟩

-- 442:36-37 definition VectorContinuousOn | Continuity relative to the set at all its members.
abbrev p442_l36 (f : Point m → Point n) (E : Set (Point m)) := ContinuousOn f E

-- 442:38-40 notation EuclideanContinuousFamily | Continuous maps on a subtype with the indicated target, defaulting to scalars.
abbrev p442_l38 (E : Set (Point m)) (Y : Type := ℝ) [TopologicalSpace Y] := ContinuousMap E Y

-- 442:41-45 example ContinuousProjections | Every coordinate projection is continuous and onto.
theorem example_7_2_6 (i : Fin m) : Continuous (fun x : Point m => x i) ∧
    Function.Surjective (fun x : Point m => x i) :=
  ⟨by fun_prop,fun t => ⟨EuclideanSpace.single i t,by simp⟩⟩

-- 442:46-443:9 example IgnoreSecondVariable | Lift any continuous function of one real variable, in particular sine, by projection.
theorem example_7_2_7 (u : ℝ → ℝ) (h : Continuous u) :
    Continuous (fun z : Point 2 => u (z 0)) ∧ Continuous (fun z : Point 2 => Real.sin (z 0)) :=
  ⟨h.comp (example_7_2_6 0).1,Real.continuous_sin.comp (example_7_2_6 0).1⟩

-- 443:10-20 example PlaneCompositions | The exponential uses the product xy; the logarithm argument in the arctangent is strictly positive.
theorem p443_l10 : Continuous (fun z : Point 2 => Real.sin (z 0) + Real.exp (z 0 * z 1)) ∧
    Continuous (fun z : Point 2 => Real.arctan (Real.log (|z 0| + |z 1| + 1))) := by
  constructor
  · fun_prop
  · have h : Continuous (fun z : Point 2 => |z 0| + |z 1| + 1) := by fun_prop
    exact Real.continuous_arctan.comp (h.log (fun z => by positivity))

-- 443:21-23 claim LocalProjectionLift | A local hypothesis on a restricted real domain suffices for the lifted function.
theorem p443_l21 {u : ℝ → ℝ} {S : Set ℝ} {z : Point 2} (c : ContinuousWithinAt u S (z 0)) :
    ContinuousWithinAt (fun v : Point 2 => u (v 0)) {v | v 0 ∈ S} z :=
  c.comp (f := fun v : Point 2 => v 0) (example_7_2_6 0).1.continuousWithinAt (fun _ h => h)

-- 443:24-27 example SeparateContinuity | The mixed quotient is continuous in either argument separately and jointly exactly off the origin.
theorem example_7_2_8 : (∀ z, ContinuousAt (plane mixed) z ↔ z ≠ 0) ∧
    ∀ x, Continuous (mixed x) ∧ Continuous (fun y => mixed y x) := by
  refine ⟨fun z => ⟨?_,?_⟩,mixedSections⟩
  · rintro c rfl
    exact example_7_2_2.2.2 ⟨_,c.tendsto.mono_left nhdsWithin_le_nhds⟩
  intro hz
  unfold plane mixed
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  intro e
  apply hz
  ext i
  fin_cases i
  · change z 0 = 0
    nlinarith [sq_nonneg (z 1)]
  · change z 1 = 0
    nlinarith [sq_nonneg (z 0)]

-- 443:28-30 example RestrictContinuousMap | Continuity passes to arbitrary subsets.
theorem example_7_2_9 (c : ContinuousOn f E) (s : F ⊆ E) : ContinuousOn f F := c.mono s

abbrev RelativeVectorContinuity := @definition_7_2_6
abbrev RelativeVectorPrecision := @p441_l32
abbrev ContinuityByDeletedLimit := @p441_l50
abbrev IsolatedVectorValue := @p441_l60
abbrev ContinuousComponents := @p441_l63
abbrev IntervalPath := @p441_l82
abbrev EuclideanPointOscillation := @definition_7_2_7
abbrev LocalZeroOscillation := @local_7_2_a
abbrev LocalBoundedness := @local_7_2_b
abbrev EuclideanLocalComposition := @local_7_2_c
abbrev LocalSign := @local_7_2_d
abbrev LocalArithmetic := @local_7_2_e
abbrev VectorContinuousOn := @p442_l36
abbrev EuclideanContinuousFamily := @p442_l38
abbrev ContinuousProjections := @example_7_2_6
abbrev IgnoreSecondVariable := @example_7_2_7
abbrev PlaneCompositions := @p443_l10
abbrev LocalProjectionLift := @p443_l21
abbrev SeparateContinuity := @example_7_2_8
abbrev RestrictContinuousMap := @example_7_2_9

end
end Zorich.MathematicalAnalysis1.Chapter07
