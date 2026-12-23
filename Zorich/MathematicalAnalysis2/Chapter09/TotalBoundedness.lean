import Zorich.MathematicalAnalysis2.Chapter09.MetricCompactness

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Metric Bornology

variable {X : Type*} [MetricSpace X]

-- PDF 35:36–37. First take the centers in the set itself.
def p035_l36 (K : Set X) : Prop := FiniteGrids K

-- PDF 35:38–39. Keep just the half-radius balls meeting the set.
-- Choose one point in each such intersection as the new center.
theorem exercise_9_3_1_a (K : Set X) : p035_l36 K ↔ TotallyBounded K := by
  classical
  rw [Metric.totallyBounded_iff]
  constructor
  · intro grids ε positive
    obtain ⟨E,_,cover⟩ := grids ε positive
    refine ⟨E,E.finite_toSet,?_⟩
    intro x member
    obtain ⟨e,center,close⟩ := cover x member
    exact mem_iUnion₂.mpr ⟨e,center,mem_ball.mpr (by rw [dist_comm]; exact close)⟩
  intro ambient ε positive
  obtain ⟨E,finite,cover⟩ := ambient (ε/2) (half_pos positive)
  let S := {e ∈ E | (K ∩ ball e (ε/2)).Nonempty}
  have finiteCenters : S.Finite := finite.subset (fun _ h => h.1)
  haveI := finiteCenters.fintype
  choose center belongs using fun e : S => e.property.2
  refine ⟨(finite_range center).toFinset, ?_, ?_⟩
  · intro z hz
    obtain ⟨e,rfl⟩ := (finite_range center).mem_toFinset.mp hz
    exact (belongs e).1
  intro x member
  obtain ⟨e,chosen,close⟩ := mem_iUnion₂.mp (cover member)
  let i : S := ⟨e,chosen,x,member,close⟩
  refine ⟨center i,(finite_range center).mem_toFinset.mpr (mem_range_self i),?_⟩
  have near : dist (center i) e < ε/2 := mem_ball.mp (belongs i).2
  have near' : dist x e < ε/2 := mem_ball.mp close
  linarith [dist_triangle_right (center i) x e]

private lemma subspaceGrids {K : Set X} (grids : FiniteGrids K) :
    TotallyBounded (univ : Set K) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε positive
  obtain ⟨E,sub,cover⟩ := grids ε positive
  refine ⟨Subtype.val ⁻¹' (↑E : Set X),
    E.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
  intro x _
  obtain ⟨e,belongs,near⟩ := cover x.val x.property
  refine mem_iUnion₂.mpr ⟨⟨e,sub belongs⟩,belongs,mem_ball.mpr ?_⟩
  rw [dist_comm]
  exact near

-- PDF 35:40–41. The open interval of §9.3 Example 2 is totally
-- bounded by the finite grids of [0,1], and closed in itself.
theorem exercise_9_3_1_b_obstruction :
    let I := Ioo (0 : ℝ) 1
    p035_l36 (univ : Set I) ∧ IsClosed (univ : Set I) ∧ ¬ IsCompact (univ : Set I) := by
  intro I
  obtain ⟨closed,_,failure⟩ := example_9_3_2
  have bounded := (exercise_9_3_1_a _).mp (lemma_9_3_4 (example_9_3_1 0 1))
  have grids := (exercise_9_3_1_a I).mpr (bounded.subset Ioo_subset_Icc_self)
  exact ⟨(exercise_9_3_1_a _).mpr (subspaceGrids grids),closed,failure⟩

-- Supply the missing intersection argument by completeness. Each
-- selection from the nested sets is Cauchy by the diameter bounds.
private lemma compactOfComplete [CompleteSpace X] (bounded : TotallyBounded (univ : Set X)) :
    IsCompact (univ : Set X) := by
  apply ShrinkingBalls.coverFromGrids
    (fun K _ => (exercise_9_3_1_a K).mpr (bounded.subset (subset_univ K)))
  intro K nested inhabited closed diameter
  choose x member using inhabited
  have cauchy : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨N, small⟩ := (ShrinkingBalls.shrinks positive).exists
    exact ⟨N, fun i hi j hj =>
      (diameter N _ (nested hi (member i)) _ (nested hj (member j))).trans_lt small⟩
  obtain ⟨a, tends⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨a,mem_iInter.mpr ?_⟩
  intro n
  apply (closed n).mem_of_tendsto tends
  filter_upwards [eventually_ge_atTop n] with i later
  exact nested later (member i)

theorem exercise_9_3_1_b_corrected [CompleteSpace X] (K : Set X) :
    IsCompact K ↔ p035_l36 K ∧ IsClosed K := by
  refine ⟨fun compact => ⟨lemma_9_3_4 compact,lemma_9_3_1 compact⟩,?_⟩
  rintro ⟨grids, closed⟩
  haveI := closed.completeSpace_coe
  exact (proposition_9_3_1 K).mpr (compactOfComplete (subspaceGrids grids))

-- PDF 35:42–43. In the discrete metric of Example 2 any grid of
-- radius one must include every point, although the diameter is one.
theorem exercise_9_3_1_c (A : Type*) [DecidableEq A] [Infinite A] :
    letI := (example_9_1_2 A).toMetricSpace
    IsClosed (univ : Set A) ∧ IsBounded (univ : Set A) ∧
      ¬ p035_l36 (univ : Set A) ∧ ¬ IsCompact (univ : Set A) := by
  letI := (example_9_1_2 A).toMetricSpace
  have distance (a b : A) : dist a b = if a = b then 0 else 1 := rfl
  have noGrid : ¬ p035_l36 (univ : Set A) := by
    intro grids
    obtain ⟨E,_,cover⟩ := grids 1 one_pos
    apply (infinite_univ : (univ : Set A).Infinite)
    apply E.finite_toSet.subset
    intro a belongs
    obtain ⟨b,chosen,close⟩ := cover a belongs
    by_cases same : b = a
    · exact same ▸ chosen
    simp [distance,same] at close
  refine ⟨isClosed_univ,Metric.isBounded_iff.mpr ⟨1,?_⟩,noGrid,
    fun compact => noGrid (lemma_9_3_4 compact)⟩
  intro a _ b _
  rw [distance]
  split <;> norm_num

abbrev TotallyBoundedByGrids := @p035_l36
abbrev CentersInTheSet := @exercise_9_3_1_a
abbrev IncompleteUnitInterval := @exercise_9_3_1_b_obstruction
abbrev CompactnessInCompleteSpaces := @exercise_9_3_1_b_corrected
abbrev DiscreteBoundedNotTotallyBounded := @exercise_9_3_1_c

end
end Zorich.MathematicalAnalysis2.Chapter09
