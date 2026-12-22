import OSearcoid.MetricSpaces.Chapter11.Criteria
import OSearcoid.MetricSpaces.Chapter03.Graphs
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Metric Chapter03

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def definition_11_7_1 (f : C(unitInterval, X)) : Path (f 0) (f 1) :=
  { f with source' := rfl, target' := rfl }
abbrev PathWithItsEvaluatedEndpoints := @definition_11_7_1

theorem planeMap {T : Type*} [TopologicalSpace T] {x y : T → ℝ}
    (first : Continuous x) (second : Continuous y) :
    Continuous (fun t => (!₂[x t, y t] : Plane)) := by
  have coordinates : Continuous (fun t => ![x t, y t]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact first
    exact second
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp coordinates

theorem p215_l14 :
    ∃ f : C(unitInterval, Plane), f 0 = f 1 ∧ f 0 ≠ f ⟨1/3, by norm_num⟩ ∧
      ∀ t : unitInterval, (1/3 : ℝ) ≤ t.val → t.val ≤ 2/3 → f t = f ⟨1/3, by norm_num⟩ := by
  let position (t : unitInterval) := min (1/3 : ℝ) (min t.val (1-t.val))
  refine ⟨⟨fun t => !₂[position t, 0], planeMap (by unfold position; fun_prop) continuous_const⟩,
    ?_, ?_, ?_⟩
  · change (!₂[position 0, 0] : Plane) = !₂[position 1, 0]
    norm_num [position]
  · intro equal
    have impossible := congrArg (fun p : Plane => p 0) equal
    change position 0 = position ⟨1/3, by norm_num⟩ at impossible
    norm_num [position] at impossible
  intro t low high
  change (!₂[position t, 0] : Plane) = !₂[position ⟨1/3, by norm_num⟩, 0]
  have fixed : position t = 1/3 := min_eq_left (le_min low (by linarith))
  rw [fixed]; norm_num [position]
abbrev APlanarPathCanPauseAndRetraceItsRoute := p215_l14

def graphTrace (f : unitInterval → ℝ) : Set Plane :=
  {p | ∃ t : unitInterval, p 0 = t.val ∧ p 1 = f t}

theorem example_11_7_2 (f : C(unitInterval, ℝ)) :
    Continuous (fun t : unitInterval => (!₂[t.val, f t] : Plane)) ∧
    range (fun t : unitInterval => (!₂[t.val, f t] : Plane)) = graphTrace f ∧
    (fun p : Plane => p 1) '' graphTrace f = range f := by
  refine ⟨planeMap continuous_subtype_val f.continuous, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl, rfl⟩
    rintro ⟨t, first, second⟩
    refine ⟨t, ?_⟩
    ext i; fin_cases i
    · exact first.symm
    exact second.symm
  ext y
  constructor
  · rintro ⟨p, ⟨t, _, height⟩, rfl⟩; exact ⟨t, height.symm⟩
  rintro ⟨t, rfl⟩
  exact ⟨!₂[t.val, f t], ⟨t, rfl, rfl⟩, rfl⟩
abbrev RealPathGraphIsAPlanarTraceWhoseProjectionIsItsRange := example_11_7_2

theorem p215_l27 : ∃ g : C(unitInterval, Plane), ∀ f : unitInterval → ℝ, range g ≠ graphTrace f := by
  refine ⟨⟨fun t => !₂[0, t.val], planeMap continuous_const continuous_subtype_val⟩,
    fun f equal => ?_⟩
  have point : (!₂[1, f 1] : Plane) ∈ graphTrace f := ⟨1, rfl, rfl⟩
  rw [← equal] at point
  obtain ⟨t, hit⟩ := point
  exact zero_ne_one (α := ℝ) (congrArg (fun p : Plane => p 0) hit)
abbrev AVerticalPathCannotBeAGraphOverTheUnitInterval := p215_l27

theorem theorem_11_7_3 {f : unitInterval → X} (path : Continuous f) :
    UniformContinuous f ∧ IsPreconnected (range f) ∧ IsCompact (range f) :=
  ⟨CompactSpace.uniformContinuous_of_continuous path, isPreconnected_range path, isCompact_range path⟩
abbrev PathsAreUniformAndHaveConnectedCompactImages := @theorem_11_7_3

def definition_11_8_1 (X : Type*) [MetricSpace X] := ∀ a b : X, Joined a b
abbrev PathwiseConnected (X : Type*) [MetricSpace X] := definition_11_8_1 X

def Pathwise (S : Set X) := ∀ x ∈ S, ∀ y ∈ S, JoinedIn S x y

theorem pathwiseSubtype (S : Set X) : Pathwise S ↔ PathwiseConnected S := by
  constructor
  · rintro joined ⟨x, hx⟩ ⟨y, hy⟩
    exact (joinedIn_iff_joined hx hy).mp (joined x hx y hy)
  intro joined x hx y hy
  exact (joinedIn_iff_joined hx hy).mpr (joined _ _)

theorem example_11_8_2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PathwiseConnected E := fun a b => ⟨Path.segment a b⟩
abbrev StraightSegmentsJoinEveryPairInANormedSpace := example_11_8_2

theorem p216_l14 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : unitInterval) :
    Path.segment b a t = t.val • a + (1 - t.val) • b := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module, add_comm]
abbrev ReversedSegmentUsesTheDisplayedAffineWeights := @p216_l14

theorem p216_l31 (joined : PathwiseConnected X) (a : X) :
    let traces : Set (Set X) := {U | ∃ b : X, ∃ path : Path a b, U = range path}
    ⋃₀ traces = univ ∧ a ∈ ⋂₀ traces ∧ ∀ U ∈ traces, IsPreconnected U := by
  intro traces
  refine ⟨eq_univ_of_forall fun b => ?_, mem_sInter.mpr ?_, ?_⟩
  · obtain ⟨path⟩ := joined a b
    exact mem_sUnion.mpr ⟨_, ⟨b, path, rfl⟩, 1, path.target⟩
  · rintro _ ⟨b, path, rfl⟩
    exact ⟨0, path.source⟩
  rintro _ ⟨b, path, rfl⟩
  exact isPreconnected_range path.continuous
abbrev TracesThroughAFixedPointFormAConnectedCoverWithACommonPoint := @p216_l31

theorem theorem_11_8_4 (joined : PathwiseConnected X) : PreconnectedSpace X := by
  apply preconnectedSpace_iff_univ.mpr
  apply isPreconnected_of_forall_pair
  intro x _ y _
  obtain ⟨path⟩ := joined x y
  exact ⟨range path, subset_univ _, ⟨0, path.source⟩, ⟨1, path.target⟩,
    isPreconnected_range path.continuous⟩
abbrev PathwiseConnectedSpacesAreConnectedIncludingTheEmptySpace := @theorem_11_8_4

theorem theorem_11_8_5 (joined : PathwiseConnected X) {f : X → Y} (continuous : Continuous f) :
    Pathwise (range f) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have lift := (joinedIn_univ.mpr (joined x y)).map continuous
  rwa [image_univ] at lift
abbrev ContinuousImagesPreservePathwiseConnectedness := @theorem_11_8_5

theorem p217_l13 : PathwiseConnected unitInterval :=
  (pathwiseSubtype _).mp ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).isPathConnected
    ⟨0, le_rfl, zero_le_one⟩).joinedIn
abbrev TheUnitIntervalIsPathwiseConnected := p217_l13

theorem example_11_8_6 {f : unitInterval → X} (path : Continuous f) : Pathwise (range f) :=
  theorem_11_8_5 p217_l13 path
abbrev TheImageOfAnyPathIsPathwiseConnected := @example_11_8_6

theorem exercise_11_6 : ¬∃ f : Plane → ℝ, Continuous f ∧ Function.Injective f := by
  rintro ⟨f, continuous, injective⟩
  have rank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Plane, Chapter01.Euclidean, finrank_euclideanSpace_fin]
  have sphereConnected := isConnected_sphere rank (0 : Plane) (r := 1) zero_le_one
  obtain ⟨p, unit⟩ := sphereConnected.nonempty
  have opposite : -p ∈ sphere (0 : Plane) 1 := by simpa [mem_sphere] using unit
  have reflected : Continuous (fun z : Plane => f (-z)) := continuous.comp continuous_neg
  have collision : ∃ z ∈ sphere (0 : Plane) 1, f z = f (-z) := by
    rcases le_total (f p) (f (-p)) with first | second
    · exact sphereConnected.2.intermediate_value₂ unit opposite continuous.continuousOn
        reflected.continuousOn first (by simpa using first)
    exact sphereConnected.2.intermediate_value₂ opposite unit continuous.continuousOn
      reflected.continuousOn (by simpa using second) second
  obtain ⟨z, onSphere, equal⟩ := collision
  have zero : z = 0 := by
    ext i
    have same := congrArg (fun p : Plane => p i) (injective equal)
    change z i = -z i at same
    change z i = 0
    linarith
  simp [zero] at onSphere
abbrev NoContinuousRealFunctionInjectsTheEuclideanPlane := exercise_11_6

end OSearcoid.MetricSpaces.Chapter11
