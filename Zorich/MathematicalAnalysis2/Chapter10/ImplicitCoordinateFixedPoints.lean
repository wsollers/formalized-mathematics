import Zorich.MathematicalAnalysis2.Chapter09.Contractions
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitCoordinateContraction

namespace Zorich.MathematicalAnalysis2.Chapter10
open Filter Topology Set Metric Chapter09

variable {m n : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

-- PDF 119:55–120:44. Apply Steps 4 and 5 of the general theorem
-- using the coordinate contraction estimate. The balls are centered
-- at the original base point, so the iteration is y − C F(x,y).
theorem coordinateFixedPointGraph {p : E m × E n} {F : E m × E n → E n}
    {B : E m × E n → E n →L[ℝ] E n} (vanishes : F p = 0)
    (continuous : ContinuousAt F p) (derivatives : scalarPartialsNear p F B)
    (columns : ContinuousAt B p) (invertible : B p ∈ invertibleOperators ℝ (E n) (E n)) :
    ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ f : E m → E n,
      MapsTo f U V ∧ (∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x) ∧
      p.2 = f p.1 ∧ ContinuousAt f p.1 := by
  obtain ⟨C, left, right⟩ := invertible
  let g := fun x y => y - C (F (x,y))
  have solutions (x : E m) (y : E n) : F (x,y) = 0 ↔ g x y = y := by
    unfold g
    rw [sub_eq_self, ← map_zero C, right.injective.eq_iff, map_zero]
  obtain ⟨r, radius, contracts⟩ := coordinateContraction derivatives columns left
  have atCenter : ContinuousAt (fun x => g x p.2) p.1 :=
    continuousAt_const.sub (C.continuous.continuousAt.comp
      (continuous.comp (continuousAt_id.prodMk_nhds continuousAt_const)))
  have center : g p.1 p.2 = p.2 := (solutions p.1 p.2).mp vanishes
  -- Repeat the invariant ball construction for any smaller tolerance ε.
  have localSolutions (ε : ℝ) (positive : 0 < ε) (small : ε ≤ r) :
      ∀ᶠ x in 𝓝 p.1, ∃ y ∈ ball p.2 ε, F (x,y) = 0 ∧
        ∀ z ∈ closedBall p.2 ε, F (x,z) = 0 → z = y := by
    have close : ∀ᶠ x in 𝓝 p.1, dist (g x p.2) p.2 < ε / 2 := by
      have tends : Tendsto (fun x => g x p.2) (𝓝 p.1) (𝓝 p.2) := by
        conv_rhs => rw [center.symm]
        exact atCenter
      exact tends (ball_mem_nhds _ (half_pos positive))
    filter_upwards [ball_mem_nhds _ radius, close] with x near movesLittle
    let V := closedBall p.2 ε
    have within : V ⊆ closedBall p.2 r := closedBall_subset_closedBall small
    have mapsInside : MapsTo (g x) V (ball p.2 ε) := by
      intro y hy
      change dist (g x y) p.2 < ε
      apply lt_of_le_of_lt (dist_triangle _ (g x p.2) _)
      have estimate : dist (g x y) (g x p.2) ≤ (1 / 2 : ℝ) * dist y p.2 :=
        contracts x near p.2 (mem_closedBall_self radius.le) y (within hy)
      have distance : dist y p.2 ≤ ε := hy
      linarith
    have selfMap : MapsTo (g x) V V := fun _ hy => ball_subset_closedBall (mapsInside hy)
    letI : CompleteSpace V := isClosed_closedBall.isComplete.completeSpace_coe
    letI : Nonempty V := ⟨⟨p.2, mem_closedBall_self positive.le⟩⟩
    let T : V → V := selfMap.restrict (g x) V V
    have contraction : p051_l26 T (1 / 2) := by
      refine ⟨by norm_num, by norm_num, ?_⟩
      intro y z
      exact contracts x near z.val (within z.property) y.val (within y.property)
    obtain ⟨y, fixed, unique, _⟩ := theorem_9_7_corrected contraction
    have same : g x y.val = y.val := congrArg Subtype.val (show T y = y from fixed)
    have inside := mapsInside y.property
    rw [same] at inside
    refine ⟨y.val, inside, (solutions x _).mpr same, ?_⟩
    intro z hz zero
    have fixedPoint : definition_9_7_1 T ⟨z,hz⟩ := Subtype.ext ((solutions x z).mp zero)
    exact congrArg Subtype.val (unique ⟨z,hz⟩ fixedPoint)
  -- Choose one neighborhood, then identify all smaller solutions by uniqueness.
  obtain ⟨δ, positive, neighborhood⟩ := Metric.mem_nhds_iff.mp (localSolutions r radius le_rfl)
  have points (x : E m) (hx : x ∈ ball p.1 δ) : ∃ y ∈ ball p.2 r, F (x,y) = 0 ∧
      ∀ z ∈ closedBall p.2 r, F (x,z) = 0 → z = y := neighborhood hx
  choose! f inside zero unique using points
  have through : p.2 = f p.1 :=
    unique _ (mem_ball_self positive) _ (mem_closedBall_self radius.le) vanishes
  refine ⟨ball p.1 δ, ball_mem_nhds _ positive, ball p.2 r, ball_mem_nhds _ radius, f,
    fun x hx => inside x hx, ?_, through, ?_⟩
  · intro x hx y hy
    exact ⟨unique x hx y (ball_subset_closedBall hy), fun same => same.symm ▸ zero x hx⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [ball_mem_nhds _ positive, localSolutions (min ε r)
      (lt_min pos radius) (min_le_right _ _)] with x near smaller
    obtain ⟨y, close, solution, _⟩ := smaller
    have member := ball_subset_ball (min_le_right ε r) close
    have same := unique x near y (ball_subset_closedBall member) solution
    rw [← through, ← same]
    exact lt_of_lt_of_le close (min_le_left _ _)

end Zorich.MathematicalAnalysis2.Chapter10
