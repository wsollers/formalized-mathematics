import Vasudeva.MetricSpaces.Chapter04.Separations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S : Set X} {a b c : X}

theorem definition_4_3_1_path (S : Set X) (a b : X) :
    JoinedIn S a b ↔ ∃ f : unitInterval → X,
      Continuous f ∧ f 0 = a ∧ f 1 = b ∧ ∀ t, f t ∈ S := by
  constructor
  · rintro ⟨curve, inside⟩
    exact ⟨curve, curve.continuous, curve.source, curve.target, inside⟩
  · rintro ⟨f, continuous, start, finish, inside⟩
    exact ⟨{ toFun := f, continuous_toFun := continuous, source' := start, target' := finish },
      inside⟩
abbrev JoiningPath := @definition_4_3_1_path

def definition_4_3_1 (S : Set X) : Prop := ∀ x ∈ S, ∀ y ∈ S, JoinedIn S x y
abbrev ArcwiseConnected := @definition_4_3_1

theorem p172_l11 (inhabited : S.Nonempty) : definition_4_3_1 S ↔ IsPathConnected S := by
  constructor
  · intro paths
    exact isPathConnected_iff.mpr ⟨inhabited, fun x hx y hy => paths x hx y hy⟩
  exact fun paths x hx y hy => paths.joinedIn x hx y hy
abbrev ArcwisePathConnectedBridge := @p172_l11

theorem p172_l14 (curve : Path a b) (inside : ∀ t, curve t ∈ S) :
    ∃ reverse : Path b a, ∀ t, reverse t = curve (unitInterval.symm t) ∧
      (unitInterval.symm t : ℝ) = 1 - (t : ℝ) ∧ reverse t ∈ S :=
  ⟨curve.symm, fun t => ⟨rfl, rfl, inside _⟩⟩
abbrev ReversePath := @p172_l14

theorem p163_l08 {interval : Set ℝ} (between : interval.OrdConnected) :
    definition_4_3_1 interval := by
  intro x left y right
  exact JoinedIn.of_segment_subset ((convex_iff_ordConnected.mpr between).segment_subset left right)
abbrev IntervalsContainJoiningSegments := @p163_l08

theorem example_4_3_2_ii :
    IsPathConnected (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ∃ curve : Path z w, ∀ t, curve t = (t : ℝ) • w + (1 - (t : ℝ)) • z ∧
        curve t ∈ ball (0 : ℂ) 1 := by
  refine ⟨isPathConnected_ball zero_lt_one, fun z left w right => ⟨Path.segment z w, fun t => ?_⟩⟩
  constructor
  · rw [Path.segment_apply, AffineMap.lineMap_apply_module, add_comm]
  · apply (convex_ball (0 : ℂ) 1).segment_subset left right
    rw [← Path.range_segment]
    exact mem_range_self t
abbrev StraightPathInDisk := example_4_3_2_ii

theorem proposition_4_3_3 (base : X) :
    PathConnectedSpace X ↔ ∀ x : X, Joined x base :=
  ⟨fun paths x => paths.joined x base, fun joins =>
    ⟨⟨base⟩, fun x y => (joins x).trans (joins y).symm⟩⟩
abbrev PathsToBasepointSuffice := @proposition_4_3_3

theorem p172_l43 (first : Path a b) (second : Path b c) :
    ∃ curve : Path a c, range curve = range first ∪ range second ∧
      ∀ t : unitInterval, curve t = if (t : ℝ) ≤ 1/2 then first.extend (2 * (t : ℝ))
        else second.extend (2 * (t : ℝ) - 1) :=
  ⟨first.trans second, Path.trans_range first second, fun _ => rfl⟩
abbrev ConcatenateAtHalf := @p172_l43

theorem theorem_4_3_4 [PathConnectedSpace X] : ConnectedSpace X := inferInstance
abbrev PathsImplyConnectedness := @theorem_4_3_4

theorem p173_l05 (x : X) (curves : ∀ y : X, Path x y) :
    x ∈ ⋂ y, range (curves y) ∧ (⋃ y, range (curves y)) = univ ∧
      ∀ y, IsConnected (range (curves y)) :=
  ⟨mem_iInter.mpr (fun y => ⟨0, (curves y).source⟩),
    eq_univ_of_forall (fun y => mem_iUnion.mpr ⟨y, 1, (curves y).target⟩),
    fun y => isConnected_range (curves y).continuous⟩
abbrev ConnectedPathCover := @p173_l05

theorem p173_l18 {A B : Set X} (parts : Separation A B) (left : a ∈ A) (right : b ∈ B)
    (curve : Path a b) : Separation (curve ⁻¹' A) (curve ⁻¹' B) := by
  refine separationOfOpen ⟨0, by simpa using left⟩ ⟨1, by simpa using right⟩ ?_ ?_
    (parts.clopen.isOpen.preimage curve.continuous)
    (parts.symm.clopen.isOpen.preimage curve.continuous)
  · rw [← preimage_union, parts.2.2.1, preimage_univ]
  exact disjoint_left.mpr fun _ first second => disjoint_left.mp parts.disjoint first second
abbrev PullSeparationBackAlongPath := @p173_l18

theorem theorem_4_3_5 (paths : definition_4_3_1 S) {f : X → Y} (continuous : Continuous f) :
    definition_4_3_1 (f '' S) := by
  rintro _ ⟨x, left, rfl⟩ _ ⟨y, right, rfl⟩
  exact (paths x left y right).map continuous
abbrev ArcwiseContinuousImage := @theorem_4_3_5

theorem theorem_4_3_6 {family : Set (Set X)} (paths : ∀ T ∈ family, definition_4_3_1 T)
    (common : (⋂₀ family).Nonempty) : definition_4_3_1 (⋃₀ family) := by
  obtain ⟨base, every⟩ := common
  rintro x ⟨A, memberA, left⟩ y ⟨B, memberB, right⟩
  have first := paths A memberA x left base (mem_sInter.mp every A memberA)
  have second := paths B memberB base (mem_sInter.mp every B memberB) y right
  exact (first.mono (subset_sUnion_of_mem memberA)).trans (second.mono (subset_sUnion_of_mem memberB))
abbrev ArcwiseUnionThroughCommonPoint := @theorem_4_3_6

theorem p163_l12 {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (opened : IsOpen U) :
    IsConnected U ↔ IsPathConnected U := opened.isConnected_iff_isPathConnected
abbrev EuclideanOpenPathCriterion := @p163_l12

theorem p172_l05 (U : Set ℂ) : (IsOpen U ∧ IsConnected U) ↔
    (IsOpen U ∧ IsPathConnected U) :=
  ⟨fun pair => ⟨pair.1, pair.1.isConnected_iff_isPathConnected.mp pair.2⟩,
    fun pair => ⟨pair.1, pair.2.isConnected⟩⟩
abbrev ComplexRegionCriterion := p172_l05

theorem p174_l26 {U : Set ℂ} (opened : IsOpen U) (z : ℂ) :
    IsOpen (pathComponentIn U z) ∧ IsOpen (U \ pathComponentIn U z) := by
  refine ⟨opened.pathComponentIn z, isOpen_iff_mem_nhds.mpr ?_⟩
  intro w member
  apply Filter.mem_of_superset ((opened.pathComponentIn w).mem_nhds (mem_pathComponentIn_self member.1))
  intro v joined
  change JoinedIn U w v at joined
  exact ⟨joined.target_mem, fun reachable => member.2
    ((show JoinedIn U z v from reachable).trans joined.symm)⟩
abbrev ReachableAndUnreachableOpen := @p174_l26

theorem theorem_4_3_7 {U : Set ℂ} (opened : IsOpen U) (connected : IsConnected U) :
    IsPathConnected U := opened.isConnected_iff_isPathConnected.mp connected
abbrev OpenConnectedComplexSetHasPaths := @theorem_4_3_7

end Vasudeva.MetricSpaces.Chapter04
