import Trench.IntroductionToRealAnalysis.Chapter08.Distances
import Trench.IntroductionToRealAnalysis.Chapter01.SetOperations
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Filter Metric Topology
open scoped Classical
variable {X : Type*} [MetricSpace X] {s t : Set X} {x : X}

abbrev p535_l04 := @Chapter01.exercise_1_3_6
abbrev MetricSetDeMorgan := @p535_l04
abbrev p535_l04_a := @Chapter01.exercise_1_3_7_a
abbrev ComplementOfMetricIntersection := @p535_l04_a
abbrev p535_l04_b := @Chapter01.exercise_1_3_7_b
abbrev ComplementOfMetricUnion := @p535_l04_b

theorem definition_8_1_10 (s : Set X) (x : X) :
    (x ∈ interior s ↔ s ∈ 𝓝 x) ∧ (s ∈ 𝓝 x ↔ ∃ r > 0, ball x r ⊆ s) ∧
    (IsOpen s ↔ interior s = s) ∧ (IsClosed s ↔ IsOpen sᶜ) :=
  ⟨mem_interior_iff_mem_nhds,Metric.mem_nhds_iff,interior_eq_iff_isOpen.symm,isOpen_compl_iff.symm⟩

abbrev NeighborhoodAndInterior := @definition_8_1_10

theorem example_8_1_5 (x : X) (r : ℝ) :
    IsOpen (ball x r) ∧ ∀ y ∈ ball x r, ball y (r-dist y x) ⊆ ball x r := by
  refine ⟨isOpen_ball,?_⟩
  intro y _ z hz
  exact mem_ball.mpr ((dist_triangle z y x).trans_lt (lt_sub_iff_add_lt.mp (mem_ball.mp hz)))

abbrev OpenBallMargin := @example_8_1_5

theorem p535_l29 : IsClopen (∅ : Set X) ∧ IsClopen (univ : Set X) :=
  ⟨isClopen_empty,isClopen_univ⟩

abbrev TrivialClopens := @p535_l29

theorem p535_l31 (s : Set ℝ) : IsClopen s ↔ s = ∅ ∨ s = univ := isClopen_iff
abbrev RealClopens := p535_l31

lemma discBall (h : ∀ x y : X, dist x y = disc x y) (x : X) :
    ball x 1 = {x} := by
  ext y
  by_cases e : y = x <;> simp [mem_ball,h,disc,e]

theorem p535_l33 (h : ∀ x y : X, dist x y = disc x y) (s : Set X) : IsClopen s := by
  have op (t : Set X) : IsOpen t :=
    Metric.isOpen_iff.mpr fun x hx => ⟨1,one_pos,by simpa [discBall h] using hx⟩
  exact ⟨isOpen_compl_iff.mp (op _),op _⟩

abbrev DiscreteSubsetsClopen := @p535_l33

abbrev p535_l34 (x : X) := 𝓝[≠] x
abbrev DeletedNeighborhoods := @p535_l34

theorem p535_l35 (h : ∀ x y : X, dist x y = disc x y) (x : X) : ∅ ∈ 𝓝[≠] x := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨{x},(p535_l33 h _).2.mem_nhds (mem_singleton x),by simp⟩

abbrev EmptyDeletedNeighborhood := @p535_l35

abbrev theorem_8_1_11_a := @isOpen_iUnion
abbrev ArbitraryOpenUnion := @theorem_8_1_11_a
abbrev theorem_8_1_11_b := @isClosed_iInter
abbrev ArbitraryClosedIntersection := @theorem_8_1_11_b
abbrev definition_8_1_12_a := @derivedSet
abbrev AccumulationSet := @definition_8_1_12_a

theorem definition_8_1_12_b (s : Set X) :
    frontier s = closure s ∩ closure sᶜ ∧ closure s = s ∪ frontier s :=
  ⟨frontier_eq_closure_inter_closure,closure_eq_self_union_frontier _⟩

abbrev BoundaryAndClosure := @definition_8_1_12_b

def definition_8_1_12_c (s : Set X) (x : X) := x ∈ s ∧ x ∉ derivedSet s
abbrev IsolatedMember := @definition_8_1_12_c
abbrev definition_8_1_12_d (s : Set X) := interior sᶜ
abbrev Exterior := @definition_8_1_12_d

theorem p536_l23 (x r : ℝ) (h : 0 < r) : closure (ball x r) = closedBall x r :=
  closure_ball x h.ne'

abbrev RealBallClosure := p536_l23
abbrev theorem_8_1_13 := @isClosed_iff_derivedSet_subset
abbrev ClosedByAccumulation := @theorem_8_1_13
abbrev exercise_8_1_6_a := @Metric.closure_ball_subset_closedBall
abbrev ClosureInsideClosedBall := @exercise_8_1_6_a

theorem exercise_8_1_6_b_corrected [Nontrivial X] (h : ∀ x y : X, dist x y = disc x y) (x : X) :
    closure (ball x 1) ≠ closedBall x 1 := by
  obtain ⟨y,e⟩ := exists_ne x
  rw [discBall h,isClosed_singleton.closure_eq]
  intro k
  have m : y ∈ closedBall x 1 := by simp [mem_closedBall,h,disc,e]
  exact e (mem_singleton_iff.mp (k.symm ▸ m : y ∈ ({x} : Set X)))

abbrev DiscreteUnitBallGap := @exercise_8_1_6_b_corrected

theorem exercise_8_1_6_b_counterexample (x : Unit) :
    closure (ball x 1) = closedBall x 1 := by
  have e : ball x 1 = univ := eq_univ_of_forall fun y =>
    mem_ball.mpr (by rw [Subsingleton.elim y x,dist_self]; exact one_pos)
  rw [e,closure_univ]
  exact (eq_univ_of_forall fun y => mem_closedBall.mpr
    (by rw [Subsingleton.elim y x,dist_self]; exact zero_le_one)).symm

abbrev SingletonUnitBallEquality := exercise_8_1_6_b_counterexample
abbrev exercise_8_1_7_a := @isOpen_iInter_of_finite
abbrev FiniteOpenIntersection := @exercise_8_1_7_a
abbrev exercise_8_1_7_b := @isClosed_iUnion_of_finite
abbrev FiniteClosedUnion := @exercise_8_1_7_b

theorem exercise_8_1_8_a (u : s ∈ 𝓝 x) (h : s ⊆ t) : t ∈ 𝓝 x := mem_of_superset u h
abbrev LargerNeighborhood := @exercise_8_1_8_a

theorem exercise_8_1_8_b {I : Type*} [Finite I] {U : I → Set X} (h : ∀ i, U i ∈ 𝓝 x) :
    (⋂ i, U i) ∈ 𝓝 x := iInter_mem.mpr h
abbrev FiniteNeighborhoodIntersection := @exercise_8_1_8_b

theorem exercise_8_1_9 (h : x ∈ derivedSet s) : x ∈ interior s ∨ x ∈ frontier s := by
  have k := derivedSet_subset_closure s h
  rwa [closure_eq_interior_union_frontier] at k
abbrev AccumulationDichotomy := @exercise_8_1_9

theorem exercise_8_1_10_counterexample :
    IsolatedMember (univ : Set Unit) () ∧ () ∉ frontier (univ : Set Unit)ᶜ := by
  refine ⟨⟨mem_univ _,?_⟩,by simp⟩
  intro h
  obtain ⟨y,_,hy⟩ := accPt_iff_nhds.mp h univ univ_mem
  exact hy (Subsingleton.elim _ _)

abbrev AmbientIsolationCounterexample := exercise_8_1_10_counterexample

theorem exercise_8_1_10_corrected (h : IsolatedMember s x) (a : x ∈ derivedSet univ) :
    x ∈ frontier sᶜ := by
  rw [frontier_compl,mem_frontier_iff_notMem_interior h.1]
  intro i
  apply h.2
  apply accPt_iff_nhds.mpr
  intro U hu
  obtain ⟨y,hy,ne⟩ := accPt_iff_nhds.mp a (U ∩ s) (inter_mem hu (mem_interior_iff_mem_nhds.mp i))
  exact ⟨y,hy.1,ne⟩

abbrev IsolationAtAmbientLimit := @exercise_8_1_10_corrected

theorem exercise_8_1_11_a (h : x ∈ frontier s) :
    x ∈ derivedSet s ∨ IsolatedMember s x := by
  have k := frontier_subset_closure h
  rw [closure_eq_self_union_derivedSet] at k
  exact or_iff_not_imp_left.mpr fun n => ⟨k.resolve_right n,n⟩

abbrev BoundaryDichotomy := @exercise_8_1_11_a
theorem exercise_8_1_11_b : IsClosed s ↔ s = closure s := by
  rw [eq_comm,closure_eq_iff_isClosed]
abbrev ClosedFixedPoint := @exercise_8_1_11_b
abbrev exercise_8_1_12_a := @isClosed_frontier
abbrev ClosedBoundary := @exercise_8_1_12_a
abbrev exercise_8_1_12_b := @isOpen_interior
abbrev OpenInterior := @exercise_8_1_12_b
theorem exercise_8_1_12_c : IsOpen (Exterior s) := isOpen_interior
abbrev OpenExterior := @exercise_8_1_12_c
abbrev exercise_8_1_12_d := @isClosed_derivedSet
abbrev ClosedAccumulationSet := @exercise_8_1_12_d
abbrev exercise_8_1_12_e := @closure_closure
abbrev IdempotentClosure := @exercise_8_1_12_e
abbrev exercise_8_1_13_a := @interior_inter
abbrev InteriorIntersection := @exercise_8_1_13_a
abbrev exercise_8_1_13_b := @subset_interior_union
abbrev InteriorUnionInclusion := @exercise_8_1_13_b
abbrev exercise_8_1_14_a := @frontier_union_subset
abbrev BoundaryUnion := @exercise_8_1_14_a
abbrev exercise_8_1_14_b := @frontier_inter_subset
abbrev BoundaryIntersection := @exercise_8_1_14_b
abbrev exercise_8_1_14_c := @frontier_closure_subset
abbrev BoundaryOfClosure := @exercise_8_1_14_c
abbrev exercise_8_1_14_d := @frontier_compl
abbrev BoundaryOfComplement := @exercise_8_1_14_d
theorem exercise_8_1_14_e : frontier (s \ t) ⊆ frontier s ∪ frontier t := by
  rw [sdiff_eq]
  apply (frontier_inter_subset s tᶜ).trans
  rw [frontier_compl]
  exact union_subset_union inter_subset_left inter_subset_right
abbrev BoundaryDifference := @exercise_8_1_14_e

end Trench.IntroductionToRealAnalysis.Chapter08
