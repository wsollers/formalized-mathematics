import Zorich.MathematicalAnalysis1.Chapter07.Distance
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect

namespace Zorich.MathematicalAnalysis1.Chapter07
noncomputable section
open Set Filter Topology Metric
variable {m : ℕ} {ι : Type*} {a x : Point m} {r : ℝ} {E : Set (Point m)}

-- 431:5-11 definition EuclideanDeltaNeighborhood | A ball of positive radius about the given center.
abbrev definition_7_1_1 (a : Point m) (r : ℝ) (_ : 0 < r) := ball a r

-- 431:12-13 definition OpenBallTest | Openness is the existence of an inscribed ball at each member.
theorem definition_7_1_2 : IsOpen E ↔ ∀ x ∈ E, ∃ r > 0, ball x r ⊆ E := Metric.isOpen_iff

-- 431:14-14 example WholeSpaceOpen | The full space is open.
theorem example_7_1_1 : IsOpen (univ : Set (Point m)) := isOpen_univ

-- 431:15-16 example EmptySpaceOpen | The empty set is open.
theorem example_7_1_2 : IsOpen (∅ : Set (Point m)) := isOpen_empty

-- 431:17-31 example InscribedBall | The ball is open; any smaller radius than the remaining clearance works.
theorem example_7_1_3 (a : Point m) {r : ℝ} (_ : 0 < r) :
    IsOpen (ball a r) ∧ ∀ x ∈ ball a r, ∀ δ > 0, δ < r - dist a x → ball x δ ⊆ ball a r := by
  refine ⟨isOpen_ball,fun x _ δ _ h => ball_subset_ball' ?_⟩
  rw [dist_comm]
  linarith

-- 431:32-34 example OpenBeyondRadius | The strict exterior distance condition is open.
theorem example_7_1_4 (a : Point m) (r : ℝ) : IsOpen {x | r < dist a x} :=
  isOpen_lt continuous_const (continuous_const.dist continuous_id)

-- 431:35-36 definition ComplementTest | Closedness means openness of the complement.
theorem definition_7_1_3 : IsClosed E ↔ IsOpen Eᶜ := isOpen_compl_iff.symm

-- 431:37-40 example ClosedBallTest | The weak distance inequality gives a closed ball, also at radius zero.
theorem example_7_1_5 (a : Point m) {r : ℝ} (_ : 0 ≤ r) :
    closedBall a r = {x | dist a x ≤ r} ∧ IsClosed (closedBall a r) :=
  ⟨by ext; simp [dist_comm], isClosed_closedBall⟩

-- 431:41-44 proposition OpenUnions | An arbitrary union of opens is open.
theorem proposition_7_1_1_a {G : ι → Set (Point m)} (h : ∀ i, IsOpen (G i)) :
    IsOpen (⋃ i, G i) := isOpen_iUnion h

-- 431:45-47 proposition FiniteOpenIntersections | A finite intersection of opens is open.
theorem proposition_7_1_1_b [Finite ι] {G : ι → Set (Point m)} (h : ∀ i, IsOpen (G i)) :
    IsOpen (⋂ i, G i) := isOpen_iInter_of_finite h

-- 431:48-50 proposition ClosedIntersections | Complementation turns arbitrary closed intersections into open unions.
theorem proposition_7_1_1_a_prime {F : ι → Set (Point m)} (h : ∀ i, IsClosed (F i)) :
    IsClosed (⋂ i, F i) := by
  rw [definition_7_1_3, compl_iInter]
  exact proposition_7_1_1_a fun i => (h i).isOpen_compl

-- 431:51-54 proposition FiniteClosedUnions | Complementation turns finite closed unions into finite open intersections.
theorem proposition_7_1_1_b_prime [Finite ι] {F : ι → Set (Point m)} (h : ∀ i, IsClosed (F i)) :
    IsClosed (⋃ i, F i) := by
  rw [definition_7_1_3, compl_iUnion]
  exact proposition_7_1_1_b fun i => (h i).isOpen_compl

-- 432:4-10 construction UnionBallWitness | At a point in a union one of the constituent open sets already contains a ball.
theorem p432_l04 {G : ι → Set (Point m)} (h : ∀ i, IsOpen (G i)) (u : x ∈ ⋃ i, G i) :
    ∃ i, ∃ δ > 0, ball x δ ⊆ G i ∧ ball x δ ⊆ ⋃ j, G j := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp u
  obtain ⟨r,p,s⟩ := definition_7_1_2.mp (h i) x hi
  exact ⟨i,r,p,s,s.trans (subset_iUnion G i)⟩

-- 432:11-15 construction MinimumBallWitness | For a nonempty finite family a smallest chosen positive radius works for all members.
theorem p432_l11 [Fintype ι] [Nonempty ι] (G : ι → Set (Point m)) (δ : ι → ℝ)
    (p : ∀ i, 0 < δ i) (h : ∀ i, ball x (δ i) ⊆ G i) :
    ∃ j, 0 < δ j ∧ (∀ i, δ j ≤ δ i) ∧ ball x (δ j) ⊆ ⋂ i, G i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  have l := fun i => hj i (Finset.mem_univ i)
  exact ⟨j,p j,l,subset_iInter fun i => (ball_subset_ball (l i)).trans (h i)⟩

-- 432:16-53 formula ComplementOfFamilies | The two complement identities used in the closed-set proofs hold even without finiteness.
theorem p432_l16 (F : ι → Set (Point m)) :
    (⋂ i, F i)ᶜ = (⋃ i, (F i)ᶜ) ∧ (⋃ i, F i)ᶜ = (⋂ i, (F i)ᶜ) :=
  ⟨compl_iInter F,compl_iUnion F⟩

-- 432:54-57 example SphereClosed | The sphere is closed and its complement consists of the two strict inequalities.
theorem example_7_1_6 (a : Point m) {r : ℝ} (_ : 0 ≤ r) :
    IsClosed (sphere a r) ∧ (sphere a r)ᶜ = ball a r ∪ {x | r < dist a x} := by
  refine ⟨isClosed_sphere, ?_⟩
  ext x
  simp only [mem_compl_iff, mem_sphere, mem_union, mem_ball, mem_setOf_eq, dist_comm a x]
  exact ne_iff_lt_or_gt

-- 432:58-59 definition OpenNeighborhood | A book neighborhood is itself open and contains the point.
def definition_7_1_4 (a : Point m) (U : Set (Point m)) := IsOpen U ∧ a ∈ U

-- 432:60-61 claim BallNeighborhood | Positive balls are neighborhoods of their centers.
theorem p432_l60 (a : Point m) (h : 0 < r) : definition_7_1_4 a (ball a r) :=
  ⟨isOpen_ball, mem_ball_self h⟩

-- 432:62-63 definition InsidePoint | An open neighborhood lies inside the set.
theorem definition_7_1_5_interior : x ∈ interior E ↔ ∃ U ⊆ E, definition_7_1_4 x U :=
  mem_interior

-- 432:64-64 definition OutsidePoint | An exterior point is interior to the complement.
abbrev definition_7_1_5_exterior (E : Set (Point m)) := interior Eᶜ

-- 432:65-65 definition NeitherSide | A frontier point belongs to neither interior.
theorem definition_7_1_5_boundary :
    x ∈ frontier E ↔ x ∉ interior E ∧ x ∉ interior Eᶜ := by
  simp only [frontier_eq_inter_compl_interior,mem_inter_iff,mem_compl_iff]

-- 432:66-68 claim BothSides | Every open neighborhood of a boundary point meets both sides and conversely.
theorem p432_l66 : x ∈ frontier E ↔ ∀ U, definition_7_1_4 x U →
    (U ∩ E).Nonempty ∧ (U ∩ Eᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, _root_.mem_closure_iff, _root_.mem_closure_iff]
  exact ⟨fun ⟨h,k⟩ U u => ⟨h U u.1 u.2,k U u.1 u.2⟩,fun h =>
    ⟨fun U o t => (h U ⟨o,t⟩).1, fun U o t => (h U ⟨o,t⟩).2⟩⟩

-- 432:69-70 example BallBoundaries | Both positive-radius ball conventions have the sphere as frontier.
theorem example_7_1_7 (a : Point m) (h : 0 < r) :
    frontier (ball a r) = sphere a r ∧ frontier (closedBall a r) = sphere a r :=
  ⟨frontier_ball a h.ne', frontier_closedBall a h.ne'⟩

-- 432:71-72 example PuncturedSpace | In positive dimension the missing point is on the frontier and the exterior is empty.
theorem example_7_1_8 [NeZero m] (a : Point m) : a ∈ frontier ({a}ᶜ : Set (Point m)) ∧
    definition_7_1_5_exterior ({a}ᶜ : Set (Point m)) = ∅ := by
  have h := (dense_compl_singleton a).closure_eq
  rw [frontier_eq_closure_inter_closure, definition_7_1_5_exterior, interior_compl, h]
  simp

-- 432:73-74 example SphereBoundary | In positive dimension a sphere has empty interior and equals its frontier, even at radius zero.
theorem example_7_1_9 [NeZero m] (a : Point m) {r : ℝ} (_ : 0 ≤ r) :
    frontier (sphere a r) = sphere a r ∧ interior (sphere a r) = ∅ :=
  ⟨frontier_sphere' a r, interior_sphere' a r⟩

-- 433:4-5 definition InfiniteNeighborhoods | Accumulation is equivalent to infinitely many members in each open neighborhood.
theorem definition_7_1_6 : AccPt x (𝓟 E) ↔
    ∀ U, definition_7_1_4 x U → (E ∩ U).Infinite := by
  constructor
  · intro h U u
    rw [inter_comm]
    exact Set.Infinite.of_accPt (h.nhds_inter (u.1.mem_nhds u.2))
  intro h
  refine accPt_iff_nhds.mpr fun V hv => ?_
  obtain ⟨U,s,o,u⟩ := _root_.mem_nhds_iff.mp hv
  by_contra hn
  apply h U ⟨o,u⟩
  exact (finite_singleton x).subset fun y hy => by
    by_contra k
    exact hn ⟨y,⟨s hy.2,hy.1⟩,k⟩

-- 433:6-8 definition AdjoinLimitPoints | Closure adds precisely the accumulation points.
theorem definition_7_1_7 (E : Set (Point m)) : closure E = E ∪ {x | AccPt x (𝓟 E)} := by
  ext
  exact mem_closure_iff_clusterPt.trans clusterPt_principal

-- 433:9-10 example AccumulationOfBall | The accumulation set of a positive ball is the closed ball, the union of the ball and sphere.
theorem example_7_1_10 [NeZero m] (a : Point m) (h : 0 < r) :
    {x | AccPt x (𝓟 (ball a r))} = closedBall a r ∧ ball a r ∪ sphere a r = closedBall a r := by
  refine ⟨?_, ball_union_sphere⟩
  rw [← closure_ball a h.ne', definition_7_1_7]
  refine (union_eq_right.mpr ?_).symm
  exact fun x hx => definition_7_1_6.mpr fun U u =>
    infinite_of_mem_nhds x (inter_mem (isOpen_ball.mem_nhds hx) (u.1.mem_nhds u.2))

-- 433:11-11 example SphereClosure | Taking closure leaves a sphere unchanged.
theorem example_7_1_11 (a : Point m) (hr : 0 ≤ r) : closure (sphere a r) = sphere a r :=
  (example_7_1_6 a hr).1.closure_eq

-- 433:14-27 proposition ClosedLimitPointTest | Closed sets coincide with their closures, equivalently they contain every accumulation point.
theorem proposition_7_1_2 (F : Set (Point m)) :
    (IsClosed F ↔ F = closure F) ∧ (IsClosed F ↔ ∀ x, AccPt x (𝓟 F) → x ∈ F) :=
  ⟨closure_eq_iff_isClosed.symm.trans eq_comm, isClosed_iff_accPt⟩

abbrev EuclideanDeltaNeighborhood := @definition_7_1_1
abbrev OpenBallTest := @definition_7_1_2
abbrev WholeSpaceOpen := @example_7_1_1
abbrev EmptySpaceOpen := @example_7_1_2
abbrev InscribedBall := @example_7_1_3
abbrev OpenBeyondRadius := @example_7_1_4
abbrev ComplementTest := @definition_7_1_3
abbrev ClosedBallTest := @example_7_1_5
abbrev OpenUnions := @proposition_7_1_1_a
abbrev FiniteOpenIntersections := @proposition_7_1_1_b
abbrev ClosedIntersections := @proposition_7_1_1_a_prime
abbrev FiniteClosedUnions := @proposition_7_1_1_b_prime
abbrev SphereClosed := @example_7_1_6
abbrev OpenNeighborhood := @definition_7_1_4
abbrev BallNeighborhood := @p432_l60
abbrev InsidePoint := @definition_7_1_5_interior
abbrev OutsidePoint := @definition_7_1_5_exterior
abbrev NeitherSide := @definition_7_1_5_boundary
abbrev BothSides := @p432_l66
abbrev BallBoundaries := @example_7_1_7
abbrev PuncturedSpace := @example_7_1_8
abbrev SphereBoundary := @example_7_1_9
abbrev InfiniteNeighborhoods := @definition_7_1_6
abbrev AdjoinLimitPoints := @definition_7_1_7
abbrev AccumulationOfBall := @example_7_1_10
abbrev SphereClosure := @example_7_1_11
abbrev ClosedLimitPointTest := @proposition_7_1_2

abbrev UnionBallWitness := @p432_l04
abbrev MinimumBallWitness := @p432_l11
abbrev ComplementOfFamilies := @p432_l16

end
end Zorich.MathematicalAnalysis1.Chapter07
