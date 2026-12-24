import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter04.Maps
import Mathlib.Order.Zorn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology TopologicalSpace Chapter04 Chapter06
variable {X Y : Type*} [target : TopologicalSpace Y] {f : X → Y}

theorem problem_7_3_213_corrected {C : Set (TopologicalSpace X)} (inhabited : C.Nonempty)
    (chain : IsChain (· ≤ ·) C) (admissible : ∀ t ∈ C, @AlmostOpen X Y t target f) :
    @AlmostOpen X Y (sInf C) target f := by
  intro x U near
  rw [nhds_sInf] at near
  have ordered : DirectedOn (fun t u : TopologicalSpace X => @nhds X t x ≥ @nhds X u x) C := by
    intro t left u right
    rcases chain.total left right with finer | finer
    · exact ⟨t, left, le_rfl, nhds_mono finer⟩
    · exact ⟨u, right, nhds_mono finer, le_rfl⟩
  obtain ⟨t, member, localNear⟩ := (mem_biInf_of_directed
    (f := fun t => @nhds X t x) ordered inhabited).1 near
  exact admissible t member x U localNear
abbrev AlmostOpenAlongNonemptyChain := @problem_7_3_213_corrected

theorem problem_7_3_213_empty : ¬ @AlmostOpen Unit ℝ (sInf ∅) inferInstance (fun _ => 0) := by
  intro almost
  have near := almost () univ univ_mem
  have singleton : ({0} : Set ℝ) ∈ 𝓝 0 := by simpa using near
  obtain ⟨x, smaller, positive⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds singleton) (self_mem_nhdsWithin (s := Ioi (0:ℝ))))
  exact (show (0 : ℝ) < x from positive).ne' smaller
abbrev EmptyChainAlmostOpenFailure := problem_7_3_213_empty

private theorem maximalAlmostOpenAbove (initial : TopologicalSpace X)
    (valid : @AlmostOpen X Y initial target f) :
    ∃ t, t ≤ initial ∧ @AlmostOpen X Y t target f ∧
      ∀ u, u ≤ t → @AlmostOpen X Y u target f → t ≤ u := by
  let allowed : Set (TopologicalSpace X)ᵒᵈ := {t | @AlmostOpen X Y t target f}
  have bound : ∀ C ⊆ allowed, IsChain (· ≤ ·) C → ∀ t ∈ C, ∃ u ∈ allowed, ∀ z ∈ C, z ≤ u := by
    intro C inside ordered t member
    let D : Set (TopologicalSpace X) := C
    have admissible : ∀ z ∈ D, @AlmostOpen X Y z target f := fun _ selected => inside selected
    refine ⟨sInf D, problem_7_3_213_corrected (C := D) ⟨t, member⟩ ordered.symm admissible, ?_⟩
    intro z selected
    change sInf D ≤ (z : TopologicalSpace X)
    exact sInf_le (show (z : TopologicalSpace X) ∈ D from selected)
  obtain ⟨t, finer, maximal⟩ := zorn_le_nonempty₀ allowed bound initial valid
  exact ⟨t, finer, maximal.1, fun _ below holds => maximal.2 holds below⟩

theorem problem_7_3_214 (onto : Function.Surjective f) :
    ∃ t, @AlmostOpen X Y t target f ∧
      ∀ u, u ≤ t → @AlmostOpen X Y u target f → t ≤ u := by
  have valid : @AlmostOpen X Y (induced f target) target f := by
    intro x U near
    apply mem_of_superset _ subset_closure
    rw [← map_nhds_induced_of_surjective onto x]
    exact image_mem_map near
  obtain ⟨t, _, maximal⟩ := maximalAlmostOpenAbove _ valid
  exact ⟨t, maximal⟩
abbrev MaximalTopologyForAlmostOpenSurjection := @problem_7_3_214

def problem_7_3_215_order (fine coarse : TopologicalSpace X) :=
  Continuous[fine, coarse] id ∧ @AlmostOpen X X fine coarse id
abbrev WestonRefines := @problem_7_3_215_order

def problem_7_3_215_def (t : TopologicalSpace X) := ∀ u, WestonRefines u t → u = t
abbrev WestonMaximal := @problem_7_3_215_def

variable [original : TopologicalSpace X]

theorem problem_7_3_215_a : WestonMaximal original ↔
    ∀ S : Set X, S ⊆ interior (closure S) → IsOpen S := by
  constructor
  · intro maximal S preopen
    apply p111_l23.1
    refine maximal _ ⟨continuous_id_of_le inf_le_left, ?_⟩
    intro x U near
    rw [image_id]
    by_cases member : x ∈ S
    · rw [p111_l31 member, mem_inf_principal] at near
      obtain ⟨V, inside, opened, contains⟩ := mem_nhds_iff.1 near
      exact mem_of_superset (inter_mem (opened.mem_nhds contains)
        (mem_interior_iff_mem_nhds.1 (preopen member)))
        (opened.inter_closure.trans (closure_mono fun y pair => inside pair.1 pair.2))
    rw [p111_l37 member] at near
    exact mem_of_superset near subset_closure
  · intro criterion fine refines
    refine le_antisymm (continuous_id_iff_le.1 refines.1) ?_
    intro S opened
    apply criterion
    intro x member
    have near := refines.2 x S (@IsOpen.mem_nhds X fine _ _ opened member)
    rw [image_id] at near
    letI := original
    exact mem_interior_iff_mem_nhds.2 near
abbrev WestonMaximalIffPreopensOpen := @problem_7_3_215_a

theorem problem_7_3_215_b_corrected [Nonempty X] (maximal : WestonMaximal original) (S : Set X) :
    ¬ (Dense S ∧ Dense Sᶜ) := by
  rintro ⟨dense, complementary⟩
  have opened := problem_7_3_215_a.1 maximal S (by simp [dense.closure_eq])
  obtain ⟨x, member, outside⟩ := complementary.inter_open_nonempty S opened dense.nonempty
  exact outside member
abbrev NonemptyWestonSpaceIrresolvable := @problem_7_3_215_b_corrected

theorem problem_7_3_215_b_counterexample :
    WestonMaximal (inferInstance : TopologicalSpace Empty) ∧
      Dense (∅ : Set Empty) ∧ Dense (∅ : Set Empty)ᶜ :=
  ⟨problem_7_3_215_a.2 fun S _ => isOpen_discrete S,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩
abbrev EmptyWestonSpaceHasComplementaryDenseSets := problem_7_3_215_b_counterexample

theorem problem_7_3_216 (initial : TopologicalSpace X) :
    ∃ t, t ≤ initial ∧ WestonMaximal t := by
  have valid : @AlmostOpen X X initial initial id := by
    intro x U near
    rw [image_id]
    exact mem_of_superset near subset_closure
  obtain ⟨t, finer, almost, maximal⟩ := maximalAlmostOpenAbove initial valid
  refine ⟨t, finer, fun u refines => le_antisymm (continuous_id_iff_le.1 refines.1)
    (maximal u (continuous_id_iff_le.1 refines.1) ?_)⟩
  intro x U near
  have first := refines.2 x U near
  rw [image_id] at first
  have second := almost x _ first
  rw [image_id] at second ⊢
  letI := initial
  apply mem_of_superset second
  exact closure_minimal (closure.mono finer) isClosed_closure
abbrev EveryTopologyHasWestonMaximalRefinement := @problem_7_3_216

theorem problem_7_3_217 [T1Space X] {fine : TopologicalSpace X}
    (refines : WestonRefines fine original) (crowded : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ∀ x : X, ¬ IsOpen[fine] ({x} : Set X) := by
  intro x isolated
  apply crowded x
  have near := refines.2 x {x} (@IsOpen.mem_nhds X fine _ _ isolated rfl)
  letI := original
  apply isOpen_iff_mem_nhds.2
  rintro y (rfl : y = x)
  simpa using near
abbrev WestonRefinementPreservesAbsenceOfIsolatedPoints := @problem_7_3_217

theorem problem_7_3_218 [T2Space X] (maximal : WestonMaximal original)
    (crowded : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {sequence : ℕ → X} {x : X} (converges : Tendsto sequence atTop (𝓝 x)) :
    ∀ᶠ n in atTop, sequence n = x := by
  let away := range sequence \ {x}
  have empty : interior away = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro y member
    have different : y ≠ x := (interior_subset member).2
    obtain ⟨U, V, openU, openV, here, there, disjoint⟩ := t2_separation different
    obtain ⟨N, tail⟩ := eventually_atTop.1 (converges.eventually
      (eventually_mem_set.2 (openV.mem_nhds there)))
    let early := sequence '' (Iio N)
    have finite : early.Finite := (finite_Iio N).image _
    have near : early ∈ 𝓝 y := by
      apply mem_of_superset (inter_mem (openU.mem_nhds here) (mem_interior_iff_mem_nhds.1 member))
      rintro z ⟨inU, ⟨k, rfl⟩, _⟩
      exact ⟨k, lt_of_not_ge fun late => disjoint_left.1 disjoint inU (tail k late), rfl⟩
    apply crowded y
    apply isOpen_iff_mem_nhds.2
    intro z atPoint
    have same : z = y := atPoint
    subst z
    exact mem_of_superset (inter_mem near ((finite.sdiff.isClosed).isOpen_compl.mem_nhds
      (show y ∈ (early \ {y})ᶜ by simp))) (fun _ pair =>
        Classical.byContradiction fun outside => pair.2 ⟨pair.1, outside⟩)
  have dense := interior_eq_empty_iff_dense_compl.1 empty
  have opened := problem_7_3_215_a.1 maximal awayᶜ (by simp [dense.closure_eq])
  filter_upwards [converges.eventually (eventually_mem_set.2
    (opened.mem_nhds (show x ∈ awayᶜ by simp [away])))] with n omitted
  exact Classical.byContradiction fun different => omitted ⟨mem_range_self n, different⟩
abbrev WestonHausdorffSequencesStabilize := @problem_7_3_218

end Wilansky.TopologyForAnalysis.Chapter07
