import Wilansky.TopologyForAnalysis.Chapter09.Homeomorphic
import Wilansky.TopologyForAnalysis.Chapter08.Oscillation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology TopologicalSpace Chapter08

section
variable {X : Type*} [MetricSpace X]

-- Cap a complete distance at one, then keep a continuous real coordinate as well.
private def adjusted (f : X → ℝ) (x y : X) := max (min 1 (dist x y)) (dist (f x) (f y))

private theorem recover {f : X → ℝ} {x y : X} {r : ℝ} (small : adjusted f x y < min 1 r) :
    dist x y < r := by
  have short := (max_lt_iff.mp small).1
  exact (min_lt_iff.mp short).elim (fun impossible =>
    (not_lt_of_ge (min_le_left _ _) impossible).elim) fun close =>
      close.trans_le (min_le_right _ _)

private def withCoordinate (f : X → ℝ) (regular : Continuous f) : MetricSpace X :=
  MetricSpace.ofDistTopology (adjusted f)
    (fun x => by simp [adjusted])
    (fun x y => by simp only [adjusted, dist_comm x y, dist_comm (f x) (f y)])
    (by
      intro x y z
      apply max_le
      · refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
        rcases le_total 1 (dist x y) with large | small
        · rw [min_eq_left large]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min one_pos.le dist_nonneg))
        rw [min_eq_right small]
        rcases le_total 1 (dist y z) with large | small
        · rw [min_eq_left large]
          exact (min_le_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
        rw [min_eq_right small]
        exact (min_le_right _ _).trans (dist_triangle x y z)
      · exact (dist_triangle _ (f y) _).trans
          (add_le_add (le_max_right _ _) (le_max_right _ _)))
    (by
      intro U
      constructor
      · intro opened x member
        obtain ⟨r, pos, inside⟩ := Metric.isOpen_iff.mp opened _ member
        exact ⟨min 1 r, lt_min one_pos pos, fun y near =>
          inside (Metric.mem_ball.mpr ((dist_comm ..).trans_lt (recover near)))⟩
      · intro near
        apply isOpen_iff_mem_nhds.mpr
        intro x member
        obtain ⟨r, pos, inside⟩ := near x member
        filter_upwards [Metric.ball_mem_nhds x pos,
          (regular.tendsto x) (Metric.ball_mem_nhds (f x) pos)] with y first second
        exact inside y (max_lt (lt_of_le_of_lt (min_le_right _ _)
          ((dist_comm ..).trans_lt (Metric.mem_ball.mp first)))
          ((dist_comm ..).trans_lt (Metric.mem_ball.mp second))))
    (by
      intro x y equal
      have zero := (le_max_left _ _).trans (le_of_eq equal)
      exact dist_eq_zero.mp (le_antisymm ((min_le_iff.mp zero).resolve_left one_pos.not_ge)
        dist_nonneg))

private theorem adjustedComplete [CompleteSpace X] (f : X → ℝ) (regular : Continuous f) :
    letI := withCoordinate f regular
    CompleteSpace X := by
  suffices ∀ u : ℕ → X,
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, adjusted f (u i) (u j) < ε) →
        ∃ x, Tendsto u atTop (𝓝 x) by
    letI metric := withCoordinate f regular
    exact Metric.complete_of_cauchySeq_tendsto fun u small => this u (Metric.cauchySeq_iff.mp small)
  intro u small
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  obtain ⟨N, close⟩ := small _ (lt_min one_pos pos)
  exact ⟨N, fun i hi j hj => recover (close i hi j hj)⟩
end

theorem problem_9_1_103_busemann {M : Type*} [source : MetricSpace M] [LocallyCompactSpace M] :
    ∃ d : MetricSpace M, d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      source.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧ (letI := d.toPseudoMetricSpace.toUniformSpace
        letI := d.toPseudoMetricSpace.toBornology
        ∀ S : Set M, IsComplete S ↔ IsClosed S ∧ Bornology.IsBounded S) := by
  haveI := problem_9_2_101_compact (M := M)
  letI := completelyMetrizableMetric M
  haveI := complete_completelyMetrizableMetric M
  let f : M → ℝ := fun _ => 0
  haveI := adjustedComplete f continuous_const
  refine ⟨withCoordinate f continuous_const, rfl, ?_⟩
  letI := withCoordinate f continuous_const
  intro S
  have bounded : Bornology.IsBounded S := by
    apply Metric.isBounded_iff.mpr
    refine ⟨1, fun x _ y _ => ?_⟩
    exact max_le (min_le_left _ _) (by change dist (0:ℝ) 0 ≤ 1; simp)
  exact ⟨fun subset => ⟨subset.isClosed, bounded⟩, fun pair => pair.1.isComplete⟩
abbrev LocallyCompactMetricAdmitsClosedBoundedCompletenessTest := @problem_9_1_103_busemann

-- A real coordinate that exceeds n outside the n-th set of a compact exhaustion.
private theorem exists_coordinate (X : Type*) [MetricSpace X] [LocallyCompactSpace X]
    [SeparableSpace X] :
    ∃ f : X → ℝ, Continuous f ∧ ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, (n : ℝ) ≤ f x := by
  haveI := UniformSpace.secondCountable_of_separable X
  let K : CompactExhaustion X := default
  obtain ⟨g, above⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : X => {r : ℝ | ∀ n : ℕ, x ∉ K n → (n : ℝ) ≤ r})
    (by
      intro x a ha b hb s t hs ht sum n outside
      have first := mul_le_mul_of_nonneg_left (ha n outside) hs
      have second := mul_le_mul_of_nonneg_left (hb n outside) ht
      simp only [smul_eq_mul]
      calc (n : ℝ) = s * n + t * n := by rw [← add_mul, sum, one_mul]
        _ ≤ _ := add_le_add first second)
    (by
      intro x
      obtain ⟨m, hm⟩ := K.exists_mem_nhds x
      refine ⟨m, ?_⟩
      filter_upwards [hm] with y inside n outside
      exact Nat.cast_le.mpr (le_of_not_ge fun le => outside (K.subset le inside)))
  exact ⟨g, g.continuous, fun n => ⟨K n, K.isCompact n, fun x outside => above x n outside⟩⟩

-- The space starts with a metric because of Errata Wilansky-052.
theorem problem_9_1_103_busemann_compact {M : Type*} [source : MetricSpace M]
    [LocallyCompactSpace M] [SeparableSpace M] :
    ∃ d : MetricSpace M, d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      source.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
      (letI := d.toPseudoMetricSpace.toBornology
        ∀ S : Set M, IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S) := by
  obtain ⟨f, regular, proper⟩ := exists_coordinate M
  refine ⟨withCoordinate f regular, rfl, ?_⟩
  letI := withCoordinate f regular
  intro S
  refine ⟨fun compact => ⟨compact.isClosed, compact.isBounded⟩, fun ⟨closed, bounded⟩ => ?_⟩
  obtain ⟨R, near⟩ := Metric.isBounded_iff.mp bounded
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isCompact_empty
  obtain ⟨n, large⟩ := exists_nat_gt (f x + R)
  obtain ⟨K, compact, outside⟩ := proper n
  refine compact.of_isClosed_subset closed fun y hy => ?_
  by_contra away
  have gap : dist (f y) (f x) ≤ R := (le_max_right _ _).trans (near hy hx)
  have := (abs_le.mp ((Real.dist_eq _ _).symm.trans_le gap)).2
  linarith [outside y away]
abbrev SeparableLocallyCompactMetricHasProperMetric := @problem_9_1_103_busemann_compact

private abbrev pointedRay := ({0} : Set ℝ) ∪ Ioi 1
private def origin : pointedRay := ⟨0, .inl rfl⟩

theorem problem_9_1_209 :
    ∃ d : MetricSpace (↥pointedRay), d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced Subtype.val inferInstance ∧ (letI := d.toPseudoMetricSpace.toUniformSpace
        letI := d.toPseudoMetricSpace.toDist
        CompleteSpace (↥pointedRay) ∧ ∀ x : pointedRay, 1 < x.val →
          ∃ y : pointedRay, 1 < y.val ∧ dist origin y < dist origin x) := by
  haveI : TopologicallyComplete (↥pointedRay) := problem_9_1_204
    (isClosed_singleton.isGδ.union isOpen_Ioi.isGδ)
  haveI := IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace (X := ↥pointedRay)
  letI := completelyMetrizableMetric (↥pointedRay)
  haveI := complete_completelyMetrizableMetric (↥pointedRay)
  let f := (Subtype.val : pointedRay → ℝ)
  have radial (x : pointedRay) (above : 1 < x.val) : adjusted f origin x = x.val := by
    have distance : dist (f origin) (f x) = x.val := by
      change dist (0:ℝ) x.val = _
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (one_pos.trans above)]
    unfold adjusted
    rw [distance, max_eq_right ((min_le_left _ _).trans above.le)]
  refine ⟨withCoordinate f continuous_subtype_val, rfl,
    adjustedComplete f continuous_subtype_val, fun x above => ?_⟩
  obtain ⟨t, higher, lower⟩ := exists_between above
  let y : pointedRay := ⟨t, .inr higher⟩
  refine ⟨y, higher, ?_⟩
  change adjusted f origin y < adjusted f origin x
  rw [radial y higher, radial x above]
  exact lower
abbrev CompletePointedRayNeedNotAttainNearestDistance := problem_9_1_209

theorem problem_9_2_203 :
    ∃ Y : Type, ∃ _ : MetricSpace Y, ∃ j : ℝ → Y, HCompletion j ∧
      ∃ a b c : Y, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (range j)ᶜ = {a,b,c} := by
  obtain ⟨K, e, model, _, infinite⟩ := problem_8_4_101
  haveI := model.1.1
  obtain ⟨a, outsideA⟩ := infinite.nonempty
  obtain ⟨b, outsideB, different⟩ := infinite.exists_notMem_finite (finite_singleton a)
  obtain ⟨c, outsideC, apart⟩ := infinite.exists_notMem_finite ((finite_singleton b).insert a)
  let S := range e ∪ ({a,b,c} : Set K)
  haveI : TopologicallyComplete S := problem_9_1_204
    ((theorem_8_4_1 model).isGδ.union (((finite_singleton c).insert b).insert a).isClosed.isGδ)
  haveI := IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace (X := ↥S)
  let j : ℝ → S := fun x => ⟨e x, .inl (mem_range_self x)⟩
  have embedded : IsEmbedding j := model.1.2.1.codRestrict S (fun x => .inl (mem_range_self x))
  have dense : DenseRange j := by
    intro y
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← range_comp]
    exact model.1.2.2 y.val
  refine ⟨S, completelyMetrizableMetric (↥S), j,
    ⟨complete_completelyMetrizableMetric (↥S), embedded, dense⟩,
    ⟨a, .inr (by simp)⟩, ⟨b, .inr (by simp)⟩, ⟨c, .inr (by simp)⟩,
    fun same => different (congrArg Subtype.val same.symm),
    fun same => apart (.inl (congrArg Subtype.val same.symm)),
    fun same => apart (.inr (congrArg Subtype.val same.symm)), ?_⟩
  ext y
  have equivalent : y ∈ range j ↔ y.val ∈ range e :=
    ⟨fun ⟨x, hit⟩ => ⟨x, congrArg Subtype.val hit⟩, fun ⟨x, hit⟩ => ⟨x, Subtype.ext hit⟩⟩
  rw [mem_compl_iff, equivalent]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro absent
    rcases y.property.resolve_left absent with ha | hb | hc
    · exact .inl (Subtype.ext ha)
    · exact .inr (.inl (Subtype.ext hb))
    · exact .inr (.inr (Subtype.ext hc))
  · rintro (rfl | rfl | rfl)
    · exact outsideA
    · exact outsideB
    · exact outsideC
abbrev LineAdmitsThreePointMetricHCompletion := problem_9_2_203

end Wilansky.TopologyForAnalysis.Chapter09
