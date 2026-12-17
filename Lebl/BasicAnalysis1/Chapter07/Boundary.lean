import Lebl.BasicAnalysis1.Chapter07.Connected

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric
open scoped Topology
variable {X : Type*} [MetricSpace X] {S T : Set X} {x : X}

theorem definition_7_2_18 (S : Set X) :
    closure S = ⋂₀ {T | IsClosed T ∧ S ⊆ T} := by
  exact Subset.antisymm (subset_sInter fun _ h => closure_minimal h.2 h.1)
    (sInter_subset_of_mem ⟨isClosed_closure,subset_closure⟩)
abbrev IntersectionOfClosedSupersets := @definition_7_2_18 -- 269:42-46 Closure is the intersection of all closed supersets.

theorem proposition_7_2_19 (S : Set X) :
    IsClosed (closure S) ∧ S ⊆ closure S ∧ (IsClosed S → closure S = S) :=
  ⟨isClosed_closure,subset_closure,IsClosed.closure_eq⟩
abbrev BasicClosureLaws := @proposition_7_2_19 -- 270:3-8 Closedness, inclusion and equality on closed sets.

theorem example_7_2_20 : closure (Ioo (0:ℝ) 1) = Icc 0 1 ∧
    ∀ T : Set ℝ, IsClosed T → Ioo 0 1 ⊆ T → 0 ∈ T ∧ 1 ∈ T := by
  refine ⟨closure_Ioo zero_ne_one,fun T h k => ?_⟩
  have t := closure_minimal k h
  rw [closure_Ioo zero_ne_one] at t; exact ⟨t (by simp),t (by simp)⟩
abbrev BothEndpointsAdded := example_7_2_20 -- 270:9-11 Both endpoints belong to every closed superset.

theorem example_7_2_21 :
    closure (Subtype.val ⁻¹' Ioo 0 1 : Set (Ioi (0:ℝ))) = Subtype.val ⁻¹' Ioc 0 1 := by
  ext x
  rw [closure_subtype,image_preimage_eq_inter_range,Subtype.range_val,
    inter_eq_left.mpr (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1),closure_Ioo zero_ne_one]
  exact ⟨fun h => ⟨x.property,h.2⟩,fun h => ⟨h.1.le,h.2⟩⟩
abbrev OnlyUpperEndpointAdded := example_7_2_21 -- 270:12-15 Relative closure in the positive half-line adds only the right endpoint.

theorem proposition_7_2_22 : x ∈ closure S ↔ ∀ r > 0, (ball x r ∩ S).Nonempty := by
  rw [Metric.mem_closure_iff]
  exact ⟨fun h r p => let ⟨y,i,k⟩ := h r p; ⟨y,by rwa [mem_ball,dist_comm],i⟩,
    fun h r p => let ⟨y,k,i⟩ := h r p; ⟨y,i,(dist_comm x y).trans_lt k⟩⟩
abbrev BallTestForClosure := @proposition_7_2_22 -- 270:16-29 Every positive-radius ball meets the set.

theorem definition_7_2_23 (S : Set X) :
    interior S = {x ∈ S | ∃ r > 0, ball x r ⊆ S} ∧ frontier S = closure S \ interior S := by
  refine ⟨?_,rfl⟩
  ext x
  exact ⟨fun h => ⟨interior_subset h,Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)⟩,
    fun h => mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr h.2)⟩
abbrev InteriorAndBoundary := @definition_7_2_23 -- 270:30-39 Interior by an included ball and boundary by set difference.

theorem example_7_2_24 : closure (Ioc (0:ℝ) 1) = Icc 0 1 ∧
    interior (Ioc (0:ℝ) 1) = Ioo 0 1 ∧ frontier (Ioc (0:ℝ) 1) = {0,1} :=
  ⟨closure_Ioc zero_ne_one,interior_Ioc,frontier_Ioc zero_lt_one⟩
abbrev MixedEndpointBoundary := example_7_2_24 -- 270:40-41 The two boundary points have opposite membership in the half-open interval.

theorem example_7_2_25 (d : DiscreteDistances X) (x : X) :
    closure {x} = {x} ∧ interior {x} = {x} ∧ frontier {x} = ∅ := by
  have o : IsOpen {x} := by rw [← discreteUnit d]; exact isOpen_ball
  simp [frontier,isClosed_singleton.closure_eq,o.interior_eq]
abbrev DiscreteSingletonBoundary := @example_7_2_25 -- 271:3-4 The discrete singleton has empty frontier.

theorem proposition_7_2_26 (S : Set X) : IsOpen (interior S) ∧ IsClosed (frontier S) :=
  ⟨isOpen_interior,isClosed_frontier⟩
abbrev InteriorOpenFrontierClosed := @proposition_7_2_26 -- 271:5-10 Topological types of interior and boundary.

theorem proposition_7_2_27 : x ∈ frontier S ↔ ∀ r > 0,
    (ball x r ∩ S).Nonempty ∧ (ball x r ∩ Sᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure,mem_inter_iff,proposition_7_2_22,proposition_7_2_22]
  exact ⟨fun h r p => ⟨h.1 r p,h.2 r p⟩,fun h =>
    ⟨fun r p => (h r p).1,fun r p => (h r p).2⟩⟩
abbrev TwoSidedBallTest := @proposition_7_2_27 -- 271:11-32 Every ball at a boundary point meets both sides.

theorem corollary_7_2_28 (S : Set X) : frontier S = closure S ∩ closure Sᶜ :=
  frontier_eq_closure_inter_closure
abbrev BoundaryByClosures := @corollary_7_2_28 -- 271:33-36 Common part of the two closures.

theorem exercise_7_2_6 (S : Set X) :
    ∃ C : S → Set X, (∀ x, IsClosed (C x)) ∧ S = ⋃ x, C x :=
  ⟨fun x => {x.val},fun _ => isClosed_singleton,
    Subset.antisymm (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩)
      (iUnion_subset fun x => singleton_subset_iff.mpr x.property)⟩
abbrev UnionOfClosedSingletons := @exercise_7_2_6 -- 272:17-17 Every set, in particular every open set, is a union of closed sets.

theorem exercise_7_2_7_a : IsClosed S ↔ frontier S ⊆ S := frontier_subset_iff_isClosed.symm
abbrev ContainsFrontier := @exercise_7_2_7_a -- 272:18-19 Closed exactly when all boundary points belong.

theorem exercise_7_2_7_b : IsOpen S ↔ frontier S ∩ S = ∅ := by
  rw [← isClosed_compl_iff,exercise_7_2_7_a,frontier_compl]
  constructor
  · intro h; exact eq_empty_iff_forall_notMem.mpr fun _ i => h i.1 i.2
  · intro h x hx i
    have k : x ∈ frontier S ∩ S := ⟨hx,i⟩
    rw [h] at k; exact k
abbrev AvoidsFrontier := @exercise_7_2_7_b -- 272:20-20 Open exactly when every boundary point is excluded.

theorem p264_l45 : (IsOpen S ↔ frontier S ∩ S = ∅) ∧
    (IsClosed S ↔ ∀ x ∉ S, ∃ r > 0, ∀ y ∈ S, r ≤ dist y x) := by
  refine ⟨exercise_7_2_7_b,?_⟩
  rw [← isOpen_compl_iff,Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨r,p,i⟩ := h x hx
    exact ⟨r,p,fun _ m => not_lt.mp fun k => i k m⟩
  · intro h x hx
    obtain ⟨r,p,i⟩ := h x hx
    exact ⟨r,p,fun y m k => (i y k).not_gt m⟩
abbrev ExteriorDistanceCriterion := @p264_l45 -- 264:45-48 Opens omit their boundary; for closed sets each outside point has its own positive distance bound.

theorem exercise_7_2_8_a : IsOpen S ↔ interior S = S := interior_eq_iff_isOpen.symm
abbrev FixedByInterior := @exercise_7_2_8_a -- 272:21-22 Openness as a fixed point.

theorem exercise_7_2_8_b (o : IsOpen T) (h : T ⊆ S) : T ⊆ interior S := interior_maximal h o
abbrev LargestOpenSubset := @exercise_7_2_8_b -- 272:23-23 Every included open set lies inside the interior.

theorem exercise_7_2_13_a (x : X) {r : ℝ} (_ : 0 < r) :
    closure (ball x r) ⊆ closedBall x r := closure_minimal ball_subset_closedBall isClosed_closedBall
abbrev ClosureOfBallBound := @exercise_7_2_13_a -- 272:38-39 Closure of the open ball stays inside the closed ball.

theorem exercise_7_2_13_b : closure (ball (0:ℕ) 1) ≠ closedBall 0 1 := by
  rw [(isClosed_discrete _).closure_eq]
  intro h
  have i : 1 ∈ closedBall (0:ℕ) 1 := by simp [mem_closedBall,Nat.dist_eq]
  rw [← h] at i; norm_num [mem_ball,Nat.dist_eq] at i
abbrev BallClosureCanBeSmaller := exercise_7_2_13_b -- 272:40-40 On the naturals the closed unit ball includes an extra point.

theorem exercise_7_2_14 : interior S = ⋃₀ {T | IsOpen T ∧ T ⊆ S} :=
  Subset.antisymm (subset_sUnion_of_mem ⟨isOpen_interior,interior_subset⟩)
    (sUnion_subset fun _ h => interior_maximal h.2 h.1)
abbrev InteriorAsUnion := @exercise_7_2_14 -- 272:41-41 Interior as the union of all included opens.

end Lebl.BasicAnalysis1.Chapter07
