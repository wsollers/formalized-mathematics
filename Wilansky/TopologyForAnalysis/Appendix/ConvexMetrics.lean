import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Metric Topology
variable {X : Type*} [MetricSpace X]

-- Metric convexity only asks for a point strictly between the endpoints,
-- not for a prescribed division ratio or an ambient vector space.
def MengerConvex (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b : X, a ≠ b → ∃ z, a ≠ z ∧ z ≠ b ∧ dist a b = dist a z + dist z b

private def straight (x : X) (S : Set X) :=
  ∀ a ∈ S, ∀ b ∈ S, dist a b = |dist a x - dist b x|

private theorem maximalSegment (x y : X) :
    ∃ S : Set X, x ∈ S ∧ y ∈ S ∧ straight x S ∧
      ∀ z, (∀ c ∈ S, dist z c = |dist z x - dist c x|) → z ∈ S := by
  have start : straight x {x,y} := by
    intro a ha b hb
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [abs_of_nonneg dist_nonneg,dist_comm]
  have upper (C : Set (Set X)) (inside : C ⊆ {S | straight x S})
      (chain : IsChain (· ⊆ ·) C) (_ : C.Nonempty) :
      ∃ S ∈ {S | straight x S}, ∀ T ∈ C, T ⊆ S := by
    refine ⟨⋃₀ C,?_,fun _ member => subset_sUnion_of_mem member⟩
    rintro a ⟨S,left,first⟩ b ⟨T,right,second⟩
    obtain ⟨K,member,s,t⟩ := chain.directedOn _ left _ right
    exact (show straight x K from inside member) a (s first) b (t second)
  obtain ⟨S,contains,maximal⟩ := zorn_subset_nonempty {S | straight x S} upper _ start
  have line : straight x S := maximal.1
  refine ⟨S,contains (by simp),contains (by simp),line,?_⟩
  intro z compatible
  have bigger : straight x (insert z S) := by
    rintro a (rfl | ha) b (rfl | hb)
    · simp
    · exact compatible _ hb
    · rw [dist_comm,abs_sub_comm]; exact compatible _ ha
    · exact line _ ha _ hb
  exact maximal.2 bigger (subset_insert _ _) (mem_insert _ _)

-- Completeness closes the set of distances on a maximal straight set.
-- A gap would let us insert one more point between its endpoints.
private theorem divideDistance [CompleteSpace X] (convex : MengerConvex X)
    (x y : X) {r : ℝ} (positive : 0 ≤ r) (within : r ≤ dist y x) :
    ∃ z, dist z x = r ∧ dist y z = dist y x - r := by
  obtain ⟨S,start,finish,line,insertPoint⟩ := maximalSegment x y
  have closed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro z near
    apply insertPoint
    intro c member
    exact closure_minimal (t := {p | dist p c = |dist p x - dist c x|})
      (fun p hit => line p hit c member) (isClosed_eq (by fun_prop) (by fun_prop)) near
  haveI := closed.isComplete.completeSpace_coe
  let height := fun p : S => dist p.val x
  have preserves : Isometry height := by
    apply Isometry.of_dist_eq
    intro a b
    rw [Real.dist_eq]
    exact (line _ a.property _ b.property).symm
  have sealed := preserves.isClosedEmbedding.isClosed_range
  suffices r ∈ range height by
    obtain ⟨z,rfl⟩ := this
    exact ⟨z.val,rfl,(line _ finish _ z.property).trans (abs_of_nonneg (sub_nonneg.mpr within))⟩
  by_contra absent
  have left := (sealed.inter isClosed_Iic).isGreatest_csSup
    (show (range height ∩ Iic r).Nonempty from
      ⟨0,⟨⟨x,start⟩,dist_self _⟩,positive⟩) ⟨r,fun _ h => h.2⟩
  have right := (sealed.inter isClosed_Ici).isLeast_csInf
    (show (range height ∩ Ici r).Nonempty from
      ⟨dist y x,⟨⟨y,finish⟩,rfl⟩,within⟩) ⟨r,fun _ h => h.2⟩
  obtain ⟨a,ha⟩ := left.1.1
  obtain ⟨b,hb⟩ := right.1.1
  have low : dist a.val x < r :=
    lt_of_le_of_ne (ha.le.trans left.1.2) (fun eq => absent ⟨a,eq⟩)
  have high : r < dist b.val x :=
    lt_of_le_of_ne (right.1.2.trans hb.ge) (fun eq => absent ⟨b,eq.symm⟩)
  obtain ⟨z,first,second,between⟩ := convex a.val b.val
    (fun eq => (low.trans high).ne (congrArg (fun p => dist p x) eq))
  have length := line _ a.property _ b.property
  rw [abs_of_nonpos (sub_nonpos.mpr (low.trans high).le)] at length
  have lower : dist z x = dist a.val x + dist a.val z := by
    linarith only [length,between,dist_triangle_left z x a.val,dist_triangle_left b.val x z]
  have upper : dist b.val x = dist z x + dist z b.val := by linarith only [length,between,lower]
  have split (c : X) (member : c ∈ S) : dist c x ≤ dist a.val x ∨ dist b.val x ≤ dist c x := by
    rcases le_total (dist c x) r with le | le
    · exact Or.inl ((left.2 ⟨⟨⟨c,member⟩,rfl⟩,le⟩).trans ha.ge)
    exact Or.inr (hb.le.trans (right.2 ⟨⟨⟨c,member⟩,rfl⟩,le⟩))
  have hit : z ∈ S := by
    apply insertPoint
    intro c member
    refine le_antisymm ?_ (abs_dist_sub_le _ _ _)
    rcases split c member with le | le
    · have part := line _ a.property _ member
      rw [abs_of_nonneg (sub_nonneg.mpr le)] at part
      linarith only [dist_triangle_left z c a.val,part,lower,le_abs_self (dist z x - dist c x)]
    · have part := line _ b.property _ member
      rw [abs_of_nonpos (sub_nonpos.mpr le)] at part
      linarith only [dist_triangle z b.val c,part,upper,neg_le_abs (dist z x - dist c x)]
  rcases split z hit with le | le
  · linarith only [le,lower,dist_pos.mpr first]
  · linarith only [le,upper,dist_pos.mpr second]

private theorem radialApproximation [CompleteSpace X] (convex : MengerConvex X)
    (x y : X) {r δ : ℝ} (radius : 0 ≤ r) (step : 0 ≤ δ) (bound : dist y x ≤ r + δ) :
    ∃ z ∈ closedBall x r, dist y z ≤ δ := by
  rcases le_total (dist y x) r with inside | beyond
  · exact ⟨y,inside,by rwa [dist_self]⟩
  obtain ⟨z,first,second⟩ := divideDistance convex x y radius beyond
  exact ⟨z,first.le,by linarith⟩

private theorem compactBalls [CompleteSpace X] [LocallyCompactSpace X]
    (convex : MengerConvex X) (x : X) (R : ℝ) (positive : 0 ≤ R) :
    IsCompact (closedBall x R) := by
  let radii := {r : ℝ | 0 ≤ r ∧ IsCompact (closedBall x r)}
  have closed : IsClosed radii := by
    apply isClosed_of_closure_subset
    intro r near
    refine ⟨closure_minimal (t := Ici 0) (fun _ h => h.1) isClosed_Ici near,
      isCompact_iff_totallyBounded_isComplete.mpr ⟨Chapter07.p147_l46.mpr ?_,isClosed_closedBall.isComplete⟩⟩
    intro ε pos
    obtain ⟨s,close,nonnegative,compact⟩ := mem_closure_iff_nhds.mp near
      (Ioi (r - ε/2)) (lt_mem_nhds (show r - ε/2 < r by linarith))
    obtain ⟨T,few,cover⟩ := Chapter07.p147_l46.mp compact.totallyBounded (ε/2) (half_pos pos)
    refine ⟨T,few,fun y member => ?_⟩
    have le : dist y x ≤ r := member
    change r - ε/2 < s at close
    obtain ⟨z,inside,small⟩ := radialApproximation convex x y nonnegative (half_pos pos).le
      (by linarith)
    obtain ⟨c,chosen,hit⟩ := mem_iUnion₂.mp (cover inside)
    refine mem_iUnion₂.mpr ⟨c,chosen,?_⟩
    change dist z c < ε/2 at hit
    change dist y c < ε
    linarith [dist_triangle y z c]
  have zero : 0 ∈ radii := ⟨le_rfl,by simp⟩
  suffices R ∈ radii from this.2
  apply (closed.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt zero positive
  rintro r ⟨⟨nonnegative,compact⟩,_,below⟩
  obtain ⟨δ,pos,larger⟩ := compact.exists_isCompact_cthickening
  let s := min (r + δ) R
  have advance : r < s := lt_min (lt_add_of_pos_right _ pos) below
  refine ⟨s,⟨nonnegative.trans advance.le,larger.of_isClosed_subset isClosed_closedBall ?_⟩,
    advance,min_le_right _ _⟩
  intro y member
  obtain ⟨z,inside,small⟩ := radialApproximation convex x y nonnegative pos.le
    ((mem_closedBall.mp member).trans (min_le_left _ _))
  exact mem_cthickening_of_dist_le y z δ _ inside small

theorem p355_l83 [CompleteSpace X] [LocallyCompactSpace X] (convex : MengerConvex X)
    {S : Set X} (closed : IsClosed S) (bounded : Bornology.IsBounded S) : IsCompact S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hit⟩
  · exact isCompact_empty
  obtain ⟨r,inside⟩ := bounded.subset_closedBall x
  have nonnegative : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (inside hit))
  exact (compactBalls convex x r nonnegative).of_isClosed_subset closed inside
abbrev ClosedBoundedCompactForCompleteLocallyCompactConvexMetric := @p355_l83

end Wilansky.TopologyForAnalysis.Appendix
