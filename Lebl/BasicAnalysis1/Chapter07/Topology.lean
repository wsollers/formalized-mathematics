import Lebl.BasicAnalysis1.Chapter07.Bounds
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Separation.Lemmas

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric
open scoped Topology
variable {X : Type*} [MetricSpace X] {S T : Set X} {r : ℝ}

theorem definition_7_2_1 (x : X) (_ : 0 < r) :
    ball x r = {y | dist x y < r} ∧ closedBall x r = {y | dist x y ≤ r} := by
  constructor <;> ext y <;> simp [mem_ball,mem_closedBall,dist_comm]
abbrev StrictAndWeakBalls := @definition_7_2_1 -- 264:10-24 Ambient open and closed balls use strict and weak inequalities.

theorem example_7_2_2 (x r : ℝ) :
    ball x r = Ioo (x-r) (x+r) ∧ closedBall x r = Icc (x-r) (x+r) := by
  constructor <;> ext y <;> simp only [mem_ball,mem_closedBall,Real.dist_eq,abs_lt,
    abs_le,mem_Ioo,mem_Icc] <;> constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
abbrev RealBalls := example_7_2_2 -- 264:25-28 Real balls as symmetric intervals.

abbrev Slab := Icc (0:ℝ) 1
abbrev origin : Slab := ⟨0,by simp [Slab]⟩

theorem example_7_2_3 :
    Subtype.val '' ball origin (1/2) = Ico (0:ℝ) (1/2) ∧
    ball (0:ℝ) (1/2) = Ioo (-(1/2)) (1/2) := by
  constructor
  · ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      have d : dist y.val (0:ℝ) < 1/2 := hy
      exact ⟨y.property.1,by simpa [Real.dist_eq,abs_of_nonneg y.property.1] using d⟩
    · rintro ⟨a,b⟩
      refine ⟨⟨x,a,by linarith⟩,?_,rfl⟩
      change dist x 0 < 1/2; simpa [Real.dist_eq,abs_of_nonneg a] using b
  · simpa using (example_7_2_2 0 (1/2)).1
abbrev RelativeEndpointBall := example_7_2_3 -- 264:29-37 The left endpoint ball loses its negative half in the unit subspace.

theorem definition_7_2_4 (S : Set X) :
    (IsOpen S ↔ ∀ x ∈ S, ∃ r > 0, ball x r ⊆ S) ∧ (IsClosed S ↔ IsOpen Sᶜ) :=
  ⟨Metric.isOpen_iff,isOpen_compl_iff.symm⟩
abbrev BallTopology := @definition_7_2_4 -- 264:38-265:7 Interior balls may vary with the point; closed sets have open complements.

def p264_l43 (x : X) (S : Set X) := IsOpen S ∧ x ∈ S
abbrev OpenNeighborhood := @p264_l43 -- 264:43-44 Open neighborhoods must themselves be open.

theorem p265_l07 : IsOpen (Ioi (0:ℝ)) ∧
    ¬∃ r > (0:ℝ), ∀ x ∈ Ioi (0:ℝ), ball x r ⊆ Ioi 0 := by
  refine ⟨isOpen_Ioi,?_⟩
  rintro ⟨r,p,k⟩
  exact lt_irrefl (0:ℝ) (k (r/2) (half_pos p)
    (by rw [(example_7_2_2 ..).1]; constructor <;> linarith))
abbrev NoCommonInteriorRadius := p265_l07 -- 264:39-265:7 An open ray has no single positive ball radius working at every center.

theorem halfOpen {a b : ℝ} (h : a < b) : ¬IsOpen (Ico a b) ∧ ¬IsClosed (Ico a b) := by
  constructor
  · intro o
    have i : a ∈ interior (Ico a b) := by rw [o.interior_eq]; exact ⟨le_rfl,h⟩
    rw [interior_Ico] at i; exact lt_irrefl _ i.1
  · intro c
    have i : b ∈ closure (Ico a b) := by rw [closure_Ico h.ne]; exact ⟨h.le,le_rfl⟩
    rw [c.closure_eq] at i; exact lt_irrefl _ i.2

theorem example_7_2_5 : IsOpen (Ioi (0:ℝ)) ∧ IsClosed (Ici (0:ℝ)) ∧
    (∀ x : ℝ, 0 < x → ball x x = Ioo 0 (2*x)) ∧
    ¬IsOpen (Ico (0:ℝ) 1) ∧ ¬IsClosed (Ico (0:ℝ) 1) :=
  ⟨isOpen_Ioi,isClosed_Ici,fun x _ => by rw [(example_7_2_2 ..).1,sub_self,two_mul],
    halfOpen zero_lt_one⟩
abbrev RaysAndHalfOpenSegment := example_7_2_5 -- 265:8-17 Positive and nonnegative rays and the neither-open-nor-closed unit half interval.

theorem p265_l11_counterexample : ball (-1:ℝ) 1 ≠ Ioo (-2*(-1)) 0 := by
  intro h
  have t := mem_ball_self (x := (-1:ℝ)) zero_lt_one
  rw [h] at t; norm_num at t
abbrev NegativeRaySignFailure := p265_l11_counterexample -- 265:11-12 At minus one the printed interval is empty.

theorem p265_l11_corrected {x : ℝ} (h : x < 0) :
    ball x (-x) = Ioo (2*x) 0 ∧ ball x (-x) ⊆ Iio 0 := by
  rw [(example_7_2_2 ..).1,sub_neg_eq_add,← two_mul,add_neg_cancel]
  exact ⟨rfl,fun _ i => i.2⟩
abbrev NegativeRayBall := @p265_l11_corrected -- 265:11-12 The lower endpoint is twice the negative center.

theorem p265_l18 (x : X) : IsClosed {x} ∧ ¬IsOpen ({0} : Set ℝ) ∧
    (Subsingleton X → IsOpen {x}) := by
  refine ⟨isClosed_singleton,not_isOpen_singleton 0,fun h => ?_⟩
  rw [show ({x} : Set X) = univ from eq_univ_of_forall fun _ => h.elim _ _]
  exact isOpen_univ
abbrev SingletonBehavior := @p265_l18 -- 265:18-20 Singletons are closed; openness differs on a line and a one-point space.

theorem proposition_7_2_6 {ι κ : Type*} [Finite ι] (U : ι → Set X) (V : κ → Set X)
    (u : ∀ i, IsOpen (U i)) (v : ∀ j, IsOpen (V j)) :
    IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) ∧ IsOpen (⋂ i, U i) ∧ IsOpen (⋃ j, V j) :=
  ⟨isOpen_empty,isOpen_univ,isOpen_iInter_of_finite u,isOpen_iUnion v⟩
abbrev OpenSetOperations := @proposition_7_2_6 -- 265:21-266:11 Empty set, universe, finite intersections and arbitrary unions are open.

theorem example_7_2_7 :
    (⋂ n : ℕ, Ioo (-1/((n:ℝ)+1)) (1/(n+1))) = {0} ∧ ¬IsOpen ({0} : Set ℝ) := by
  refine ⟨?_,not_isOpen_singleton _⟩
  ext x; rw [mem_iInter,mem_singleton_iff]
  constructor
  · intro h; by_contra e
    obtain ⟨n,k⟩ := exists_nat_one_div_lt (abs_pos.mpr e)
    exact k.not_ge (abs_lt.mpr ⟨by simpa [neg_div] using (h n).1,(h n).2⟩).le
  · rintro rfl n; exact ⟨div_neg_of_neg_of_pos (by norm_num) (by positivity),by positivity⟩
abbrev ShrinkingOpenIntervals := example_7_2_7 -- 266:12-17 Infinite intersection of symmetric shrinking intervals need not be open.

theorem proposition_7_2_8 {ι κ : Type*} [Finite ι] (U : ι → Set X) (V : κ → Set X)
    (u : ∀ i, IsClosed (U i)) (v : ∀ j, IsClosed (V j)) :
    IsClosed (∅ : Set X) ∧ IsClosed (univ : Set X) ∧
    IsClosed (⋂ j, V j) ∧ IsClosed (⋃ i, U i) := by
  obtain ⟨a,b,c,d⟩ := proposition_7_2_6 (fun i => (U i)ᶜ) (fun j => (V j)ᶜ)
    (fun i => (u i).isOpen_compl) (fun j => (v j).isOpen_compl)
  exact ⟨by simpa using b.isClosed_compl,by simpa using a.isClosed_compl,
    by simpa using d.isClosed_compl,by simpa using c.isClosed_compl⟩
abbrev ClosedSetOperations := @proposition_7_2_8 -- 266:19-30 Closed sets are stable under arbitrary intersections and finite unions, including the nullary cases.
abbrev exercise_7_2_1 := @proposition_7_2_8
abbrev ClosedByComplements := @exercise_7_2_1 -- 272:5-7 Apply the open-set operations to complements.

theorem proposition_7_2_9 (x : X) (p : 0 < r) :
    IsOpen (ball x r) ∧ IsClosed (closedBall x r) ∧
    ∀ y ∈ ball x r, 0 < r-dist x y ∧ ball y (r-dist x y) ⊆ ball x r := by
  refine ⟨isOpen_ball,isClosed_closedBall,fun y hy => ?_⟩
  rw [mem_ball,dist_comm] at hy
  refine ⟨sub_pos.mpr hy,fun z hz => ?_⟩
  rw [mem_ball] at hz ⊢
  linarith [dist_triangle z y x,dist_comm x y]
abbrev BallTopologyAndMargin := @proposition_7_2_9 -- 266:33-267:9 Open and closed balls and the inner radius from the triangle inequality.

theorem exercise_7_2_2 (x : X) (_ : 0 < r) : IsClosed (closedBall x r) := isClosed_closedBall
abbrev WeakBallClosed := @exercise_7_2_2 -- 272:8-9 Closedness of the weak distance sublevel.

theorem p266_l42 :
    IsOpen (Subtype.val ⁻¹' Ico (0:ℝ) (1/2) : Set Slab) ∧
    ¬IsOpen (Ico (0:ℝ) (1/2)) ∧ ¬IsClosed (Ico (0:ℝ) (1/2)) := by
  refine ⟨?_,halfOpen (by norm_num)⟩
  have h : (Subtype.val ⁻¹' Ico (0:ℝ) (1/2) : Set Slab) = ball origin (1/2) := by
    rw [← example_7_2_3.1,Set.preimage_image_eq _ Subtype.val_injective]
  rw [h]; exact isOpen_ball
abbrev RelativeNotAmbient := p266_l42 -- 266:42-44 The half ball is open only relative to the segment.

theorem proposition_7_2_10 {a b : ℝ} (_ : a < b) :
    IsOpen (Ioo a b) ∧ IsOpen (Ioi a) ∧ IsOpen (Iio b) ∧ IsClosed (Icc a b) ∧
    IsClosed (Ici a) ∧ IsClosed (Iic b) :=
  ⟨isOpen_Ioo,isOpen_Ioi,isOpen_Iio,isClosed_Icc,isClosed_Ici,isClosed_Iic⟩
abbrev IntervalTopologies := @proposition_7_2_10 -- 266:45-48 Open and closed intervals and rays.
abbrev exercise_7_2_3 := @proposition_7_2_10
abbrev ProveIntervalTopologies := @exercise_7_2_3 -- 272:10-11 All six interval assertions.

theorem proposition_7_2_11 (Y : Set X) (U : Set Y) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U := isOpen_induced_iff
abbrev OpenTrace := @proposition_7_2_11 -- 267:10-22 Relative opens are precisely traces of ambient opens.

theorem p267_l13 : IsOpen (Ioo (-(1/2:ℝ)) (1/2)) ∧
    Ioo (-(1/2:ℝ)) (1/2) ∩ Slab = Ico 0 (1/2) := by
  refine ⟨isOpen_Ioo,?_⟩
  ext x
  simp only [Slab,mem_inter_iff,mem_Ioo,mem_Icc,mem_Ico]
  exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h =>
    ⟨⟨by linarith [h.1],h.2⟩,h.1,by linarith [h.2]⟩⟩
abbrev AmbientEndpointWitness := p267_l13 -- 267:13-14 The symmetric open half-radius interval cuts out the relative endpoint ball.

theorem p267_l23 (h : IsOpen S) : ∃ δ : S → ℝ, (∀ x, 0 < δ x) ∧
    S = ⋃ x : S, ball (x : X) (δ x) := by
  choose δ p k using fun x : S => Metric.isOpen_iff.mp h x x.property
  exact ⟨δ,p,Subset.antisymm (fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_ball_self (p _)⟩) (iUnion_subset k)⟩
abbrev UnionOfInteriorBalls := @p267_l23 -- 267:23-26 Choose one positive-radius ball at each member of an open set.

theorem p267_l17 (Y : Set X) (x : Y) (r : ℝ) :
    Subtype.val '' ball x r = ball x.val r ∩ Y := by
  exact Subset.antisymm (by rintro _ ⟨y,h,rfl⟩; exact ⟨h,y.property⟩)
    (fun y hy => ⟨⟨y,hy.2⟩,hy.1,rfl⟩)
abbrev BallInASubspace := @p267_l17 -- 267:15-18 The image of a relative ball is the trace of the ambient ball.

theorem exercise_7_2_12 (Y : Set X) {U : Set Y} (h : IsOpen U) :
    ∃ V : Set X, IsOpen V ∧ Subtype.val '' U = V ∩ Y := by
  obtain ⟨δ,_,e⟩ := p267_l23 h
  refine ⟨⋃ x : U, ball x.val.val (δ x),isOpen_iUnion fun _ => isOpen_ball,?_⟩
  calc
    Subtype.val '' U = Subtype.val '' (⋃ x : U, ball x.val (δ x)) :=
      congrArg (fun s : Set Y => Subtype.val '' s) e
    _ = _ := by rw [image_iUnion,iUnion_inter]; simp only [p267_l17]
abbrev LiftRelativeOpen := @exercise_7_2_12 -- 272:34-37 The image in the ambient space is a literal intersection.

theorem proposition_7_2_12 (o : IsOpen S) (c : IsClosed T) (U : Set S) (F : Set T) :
    (IsOpen U ↔ IsOpen (Subtype.val '' U : Set X)) ∧
    (IsClosed F ↔ IsClosed (Subtype.val '' F : Set X)) := by
  constructor
  · exact ⟨fun h => o.isOpenMap_subtype_val U h,fun h => by
      rw [← Set.preimage_image_eq U Subtype.val_injective]
      exact h.preimage continuous_subtype_val⟩
  · exact ⟨fun h => c.isClosedMap_subtype_val F h,fun h => by
      rw [← Set.preimage_image_eq F Subtype.val_injective]
      exact h.preimage continuous_subtype_val⟩
abbrev OpenAndClosedSubspaceTransfer := @proposition_7_2_12 -- 267:29-42 Openness transfers through open subspaces, closedness through closed ones.

theorem exercise_7_2_15 (c : IsClosed T) (F : Set T) :
    IsClosed F ↔ IsClosed (Subtype.val '' F : Set X) :=
  (proposition_7_2_12 (show IsOpen (univ : Set X) from isOpen_univ) c ∅ F).2
abbrev ClosedSubspaceTransfer := @exercise_7_2_15 -- 273:3-4 Both implications for closed subsets of closed subspaces.

end Lebl.BasicAnalysis1.Chapter07
