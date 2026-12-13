import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! §11.3. The literal membership restriction on PDF 674 gives the relative
derived set. The examples and the closure exercises use ambient limit points.
All ball radii in the book's definitions are positive. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Filter
open scoped Topology

variable {n : ℕ}

namespace EuclideanBasis

variable {X : Type*} [TopologicalSpace X] {x : X} {B : X → ℝ → Set X}

theorem accumulation (hb : (𝓝 x).HasBasis (0 < ·) (B x)) (E : Set X) :
    AccPt x (principal E) ↔ ∀ r > 0, ∃ y ∈ B x r ∩ E, y ≠ x := by
  rw [accPt_iff_nhds]
  constructor
  · exact fun h r hr => h _ (hb.mem_of_mem hr)
  · intro h U hU
    obtain ⟨r, hr, hsub⟩ := hb.mem_iff.mp hU
    obtain ⟨y, ⟨hy, hyE⟩, hne⟩ := h r hr
    exact ⟨y, ⟨hsub hy, hyE⟩, hne⟩

theorem boundary (hb : (𝓝 x).HasBasis (0 < ·) (B x)) (E : Set X) :
    x ∈ frontier E ↔ ∀ r > 0, (B x r ∩ E).Nonempty ∧ (B x r \ E).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff,
    mem_closure_iff_nhds_basis' hb, mem_closure_iff_nhds_basis' hb]
  exact ⟨fun h r hr => ⟨h.1 r hr, h.2 r hr⟩,
    fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩⟩

theorem isolated (hb : (𝓝 x).HasBasis (0 < ·) (B x)) (E : Set X) :
    x ∈ E \ derivedSet E ↔ x ∈ E ∧ ∃ r > 0, B x r ∩ E = {x} := by
  rw [Set.mem_sdiff, mem_derivedSet, accumulation (B := B) hb]
  constructor
  · rintro ⟨hx, h⟩
    by_contra hex
    apply h
    intro r hr
    by_contra hn
    apply hex
    refine ⟨hx, r, hr, Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨mem_of_mem_nhds (hb.mem_of_mem hr), hx⟩)⟩
    intro y hy
    exact mem_singleton_iff.mpr (Classical.byContradiction fun hne => hn ⟨y, hy, hne⟩)
  · rintro ⟨hx, r, hr, he⟩
    refine ⟨hx, fun h => ?_⟩
    obtain ⟨y, hy, hne⟩ := h r hr
    exact hne (mem_singleton_iff.mp (he ▸ hy))

theorem dense (hb : ∀ x, (𝓝 x).HasBasis (0 < ·) (B x)) (E : Set X) :
    Dense E ↔ ∀ x r, 0 < r → (B x r ∩ E).Nonempty :=
  forall_congr' fun x => mem_closure_iff_nhds_basis' (hb x)

theorem nowhere (hb : ∀ x, (𝓝 x).HasBasis (0 < ·) (B x))
    (ho : ∀ x r, IsOpen (B x r)) (E : Set X) :
    IsNowhereDense E ↔
      ∀ x r, 0 < r → ∃ y, ∃ s > 0, B y s ⊆ B x r ∩ Eᶜ := by
  rw [IsNowhereDense, interior_eq_empty_iff_dense_compl, ← interior_compl, dense hb]
  refine forall_congr' fun x => forall_congr' fun r => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨y, hy, hy'⟩
    exact ⟨y, (hb y).mem_iff.mp (inter_mem ((ho x r).mem_nhds hy)
      (mem_interior_iff_mem_nhds.mp hy'))⟩
  · rintro ⟨y, s, hs, h⟩
    have hm := (hb y).mem_of_superset hs h
    exact ⟨y, (mem_of_mem_nhds hm).1, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset hm inter_subset_right)⟩

end EuclideanBasis

abbrev p674_l16 (x : Rn n) (r : ℝ) := Metric.ball x r

abbrev EuclideanOpenBall := @p674_l16

theorem p674_l18 (x y : Rn n) (r : ℝ) :
    y ∈ Metric.ball x r ↔ ‖y - x‖ < r := by
  rw [Metric.mem_ball, dist_eq_norm]

abbrev BallMembershipByNorm := @p674_l18

theorem p674_l21 (E : Set (Rn n)) :
    IsOpen E ↔ ∀ x ∈ E, ∃ r > 0, Metric.ball x r ⊆ E :=
  Metric.isOpen_iff

abbrev EuclideanOpennessByBalls := @p674_l21

abbrev p674_l22 (x : Rn n) (U : Set (Rn n)) := IsOpen U ∧ x ∈ U

abbrev OpenNeighborhoodOfPoint := @p674_l22

theorem p674_l23 (E : Set (Rn n)) : IsClosed E ↔ IsOpen Eᶜ :=
  isOpen_compl_iff.symm

abbrev EuclideanClosedByComplement := @p674_l23

theorem p674_l24 (x : Rn n) (E : Set (Rn n)) :
    x ∈ relDerivedSet E ↔
      x ∈ E ∧ ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ E, y ≠ x := by
  rw [relDerivedSet_apply, mem_inter_iff, and_comm, mem_derivedSet,
    EuclideanBasis.accumulation (B := Metric.ball) Metric.nhds_basis_ball]

abbrev LiteralMemberLimitPoint := @p674_l24

theorem p674_l24_ambient (x : Rn n) (E : Set (Rn n)) :
    AccPt x (principal E) ↔ ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ E, y ≠ x :=
  EuclideanBasis.accumulation (B := Metric.ball) Metric.nhds_basis_ball E

abbrev AmbientLimitPointByBalls := @p674_l24_ambient

theorem p675_l04 (x : Rn n) (E : Set (Rn n)) :
    x ∈ frontier E ↔ ∀ r > 0, (Metric.ball x r ∩ E).Nonempty ∧
      (Metric.ball x r \ E).Nonempty :=
  EuclideanBasis.boundary (B := Metric.ball) Metric.nhds_basis_ball E

abbrev EuclideanBoundaryByBalls := @p675_l04

theorem p675_l06 (E : Set (Rn n)) :
    Bornology.IsBounded E ↔ ∃ M > 0, E ⊆ Metric.ball 0 M :=
  ⟨fun h => h.subset_ball_lt 0 0, fun ⟨_, _, h⟩ => Metric.isBounded_ball.subset h⟩

abbrev BoundedByOriginBall := @p675_l06

theorem exercise_11_3_1 (E : Set (Rn n)) :
    IsClosed E ↔ ∀ x, AccPt x (principal E) → x ∈ E :=
  isClosed_iff_accPt

abbrev ClosedIffContainsAmbientLimitPoints := @exercise_11_3_1

theorem exercise_11_3_2 (E : Set (Rn n)) :
    closure E = E ∪ {x | AccPt x (principal E)} :=
  closure_eq_self_union_derivedSet E

abbrev ClosureAddsAmbientLimitPoints := @exercise_11_3_2

theorem exercise_11_3_2_a (E : Set (Rn n)) : IsClosed E ↔ E = closure E :=
  closure_eq_iff_isClosed.symm.trans eq_comm

abbrev EuclideanClosedIffEqualsClosure := @exercise_11_3_2_a

theorem exercise_11_3_2_b (x : Rn n) {r : ℝ} (hr : 0 < r) :
    closure (Metric.ball x r) = {y | ‖y - x‖ ≤ r} := by
  rw [closure_ball x hr.ne']
  ext y
  rw [Metric.mem_closedBall, dist_eq_norm, mem_setOf]

abbrev ClosureOfPositiveRadiusBall := @exercise_11_3_2_b

theorem exercise_11_3_3 (E : Set (Rn n)) :
    IsOpen E ∧ IsClosed E ↔ E = ∅ ∨ E = univ :=
  and_comm.trans isClopen_iff

abbrev EuclideanClopenDichotomy := @exercise_11_3_3

theorem exercise_11_3_4_a (n : ℕ) :
    IsClopen (∅ : Set (Rn n)) ∧ IsClopen (Set.univ : Set (Rn n)) :=
  ⟨⟨isClosed_empty, isOpen_empty⟩, ⟨isClosed_univ, isOpen_univ⟩⟩

abbrev EmptyAndWholeEuclideanSpaceClopen := exercise_11_3_4_a

theorem exercise_11_3_4_b (S : Set (Set (Rn n))) (hf : S.Finite) (h : ∀ U ∈ S, IsOpen U) :
    IsOpen (⋂₀ S) :=
  hf.isOpen_sInter h

abbrev FiniteIntersectionOfEuclideanOpenSets := @exercise_11_3_4_b

theorem exercise_11_3_4_c (S : Set (Set (Rn n))) (h : ∀ U ∈ S, IsOpen U) :
    IsOpen (⋃₀ S) :=
  isOpen_sUnion h

abbrev UnionOfEuclideanOpenSets := @exercise_11_3_4_c

theorem exercise_11_3_4_d (E : Set (Rn n)) (h : IsOpen E) : IsClosed Eᶜ :=
  h.isClosed_compl

abbrev EuclideanOpenComplementClosed := @exercise_11_3_4_d

theorem exercise_11_3_4_e (S : Set (Set (Rn n))) (hf : S.Finite) (h : ∀ F ∈ S, IsClosed F) :
    IsClosed (⋃₀ S) := by
  rw [sUnion_eq_biUnion]
  exact hf.isClosed_biUnion (f := fun F => F) h

abbrev FiniteUnionOfEuclideanClosedSets := @exercise_11_3_4_e

theorem exercise_11_3_4_f (S : Set (Set (Rn n))) (h : ∀ F ∈ S, IsClosed F) :
    IsClosed (⋂₀ S) :=
  isClosed_sInter h

abbrev IntersectionOfEuclideanClosedSets := @exercise_11_3_4_f

theorem exercise_11_3_4_g (E : Set (Rn n)) (h : IsClosed E) : IsOpen Eᶜ :=
  h.isOpen_compl

abbrev EuclideanClosedComplementOpen := @exercise_11_3_4_g

/- The same three tests apply to `ℝ` and to `Rn n`. -/
section MetricDefinitions
variable {X : Type*} [MetricSpace X]

theorem exercise_11_3_6_isolated (x : X) (E : Set X) :
    x ∈ E \ derivedSet E ↔ x ∈ E ∧ ∃ r > 0, Metric.ball x r ∩ E = {x} :=
  EuclideanBasis.isolated (B := Metric.ball) Metric.nhds_basis_ball E

abbrev IsolatedByASingletonIntersection := @exercise_11_3_6_isolated

theorem exercise_11_3_6_dense (E : Set X) :
    Dense E ↔ ∀ x r, 0 < r → (Metric.ball x r ∩ E).Nonempty :=
  EuclideanBasis.dense (B := Metric.ball) (fun _ => Metric.nhds_basis_ball) E

abbrev DenseMeetsEveryBall := @exercise_11_3_6_dense

theorem exercise_11_3_6_nowhere (E : Set X) :
    IsNowhereDense E ↔
      ∀ x r, 0 < r → ∃ y, ∃ s > 0, Metric.ball y s ⊆ Metric.ball x r ∩ Eᶜ :=
  EuclideanBasis.nowhere (B := Metric.ball) (fun _ => Metric.nhds_basis_ball)
    (fun _ _ => Metric.isOpen_ball) E

abbrev NowhereDenseByNearbyHoles := @exercise_11_3_6_nowhere

end MetricDefinitions

theorem exercise_11_3_6_b (E : Set (Rn n)) : Dense E ↔ closure E = univ :=
  dense_iff_closure_eq

abbrev EuclideanDenseIffClosureEverything := @exercise_11_3_6_b

theorem exercise_11_3_6_c_forward (E : Set (Rn n)) (h : IsNowhereDense E) :
    closure E ⊆ frontier E := by
  change interior (closure E) = ∅ at h
  intro x hx
  exact ⟨hx, fun hi => (show x ∉ interior (closure E) by rw [h]; simp)
    (interior_mono subset_closure hi)⟩

abbrev NowhereDenseClosurePointsOnBoundary := @exercise_11_3_6_c_forward

/-- It is the boundary of the *closure* that characterizes nowhere density. -/
theorem exercise_11_3_6_c_corrected (E : Set (Rn n)) :
    IsNowhereDense E ↔ closure E ⊆ frontier (closure E) := by
  refine ⟨fun h => subset_closure.trans (exercise_11_3_6_c_forward _ h.closure), ?_⟩
  intro h
  exact eq_empty_of_forall_notMem fun _ hx => (h (interior_subset hx)).2 hx

abbrev NowhereDenseIffBoundaryOfClosure := @exercise_11_3_6_c_corrected

end Bruckner.ElementaryRealAnalysis.Chapter11
