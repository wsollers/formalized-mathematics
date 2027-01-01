import Zorich.MathematicalAnalysis2.Chapter11.NestedIntervalCovers
import Mathlib.Analysis.Normed.Module.Convex

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Metric Chapter09
noncomputable section

variable {n : ℕ} {ι : Type} (I : CoordinateInterval n) (J : ι → CoordinateInterval n)

/-- The compact part K outside the interior of the doubled cover. -/
def remainingPart : Set (Fin n → ℝ) := I.points \ interior (doubledCover J)

theorem compactRemainingPart : IsCompact (remainingPart I J) :=
  I.compact.diff isOpen_interior

private abbrev embed : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2

-- A segment going from the interior of a closed set to its
-- exterior meets the boundary. The segment need not belong to
-- the small set whose diameter is being tested.
private theorem crossing {A : Set (Fin n → ℝ)} (closed : IsClosed A)
    {x y : Fin n → ℝ} (inside : x ∈ interior A) (outside : y ∉ A) :
    ∃ z ∈ frontier A, dist (embed x) (embed z) ≤ dist (embed x) (embed y) ∧
      dist (embed z) (embed y) ≤ dist (embed x) (embed y) := by
  let S := segment ℝ (embed x) (embed y)
  have meet : ∃ z ∈ S, z.ofLp ∈ frontier A := by
    by_contra! avoids
    let U : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' interior A
    let V : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' Aᶜ
    have continuous := PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)
    have covered : S ⊆ U ∪ V := by
      intro z member
      by_cases belongs : z.ofLp ∈ A
      · left
        exact by_contra fun notInside => avoids z member ⟨subset_closure belongs, notInside⟩
      · exact Or.inr belongs
    have connected : IsPreconnected S := (convex_segment _ _).isPreconnected
    obtain ⟨z, _, first, second⟩ := connected U V (isOpen_interior.preimage continuous)
      (closed.isOpen_compl.preimage continuous) covered
      ⟨embed x, left_mem_segment _ _ _, inside⟩ ⟨embed y, right_mem_segment _ _ _, outside⟩
    exact second (interior_subset first)
  obtain ⟨z, member, boundary⟩ := meet
  refine ⟨z.ofLp, boundary, ?_, ?_⟩
  · rw [dist_comm]
    exact mem_closedBall.mp (segment_subset_closedBall_left _ _ member)
  · exact mem_closedBall.mp (segment_subset_closedBall_right _ _ member)

variable [Fintype ι]

-- PDF 130:11–14. The segment from x to y first gives a point
-- on the inner boundary. The shorter segment from there to y
-- gives a point on the outer boundary at distance at most |x-y|.
theorem p130_l11 (proper : ∀ i, (J i).Nondegenerate) {S : Set (Fin n → ℝ)}
    (inside : S ⊆ I.points)
    (small : Metric.diam (WithLp.toLp 2 '' S : Set (EuclideanSpace ℝ (Fin n))) <
      SetDistance (euclideanBoundary (doubledCover J)) (euclideanBoundary (tripledCover J))) :
    S ⊆ tripledCover J ∨ S ⊆ remainingPart I J := by
  by_cases contained : S ⊆ tripledCover J
  · exact Or.inl contained
  obtain ⟨y, hy, outside⟩ := Set.not_subset.mp contained
  right
  intro x hx
  refine ⟨inside hx, fun inner => ?_⟩
  have closed := (compactDoubledCover J).isClosed
  have missed : y ∉ doubledCover J := fun member =>
    outside (interior_subset (doubledInsideTripled J proper member))
  obtain ⟨a, first, _, closer⟩ := crossing closed inner missed
  have innerPoint : a ∈ doubledCover J := closed.closure_eq ▸ first.1
  have outerClosed : IsClosed (tripledCover J) :=
    isClosed_iUnion_of_finite fun i => ((J i).expand (show (1 : ℝ) < 3 by norm_num)).compact.isClosed
  obtain ⟨b, second, nearer, _⟩ := crossing outerClosed
    (doubledInsideTripled J proper innerPoint) outside
  have bounded := (I.compact.image (show Continuous embed from PiLp.continuous_toLp _ _)).isBounded
  have width := Metric.dist_le_diam_of_mem (bounded.subset (image_mono inside))
    (mem_image_of_mem embed hx) (mem_image_of_mem embed hy)
  have gap : SetDistance (euclideanBoundary (doubledCover J))
      (euclideanBoundary (tripledCover J)) ≤ dist (embed a) (embed b) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨_, _, _, _, rfl⟩
      exact dist_nonneg
    · exact ⟨embed a, ⟨a, first, rfl⟩, embed b, ⟨b, second, rfl⟩, rfl⟩
  exact small.not_ge (gap.trans (nearer.trans (closer.trans width)))

abbrev SmallDiameterSetsLieInTripledCoverOrCompactPart := @p130_l11

end
end Zorich.MathematicalAnalysis2.Chapter11
