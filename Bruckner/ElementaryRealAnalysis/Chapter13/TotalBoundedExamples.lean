import Bruckner.ElementaryRealAnalysis.Chapter13.TotalBounded
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricExercises
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.MonotoneContinuity

/-! §13.12.4. Examples and comparison of boundedness properties.
The discrete metric has distance one off the diagonal. Merely having
discrete topology is not this hypothesis. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric
open scoped Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {n : ℕ}

theorem exercise_13_12_39 (hd : ∀ x y : X, x ≠ y → dist x y = 1) (S : Set X) :
    TotallyBounded S ↔ S.Finite := by
  refine ⟨fun hs => ?_, Set.Finite.totallyBounded⟩
  obtain ⟨F, hf, hc⟩ := Metric.totallyBounded_iff.mp hs 1 zero_lt_one
  apply hf.subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
  have he : x = y := by
    by_contra h
    exact (hd x y h).ge.not_gt (mem_ball.mp hxy)
  exact he.symm ▸ hy

abbrev TotallyBoundedInUnitDiscreteMetricIffFinite := @exercise_13_12_39

theorem exercise_13_12_40 {S : Set X} (hs : TotallyBounded S) : Bornology.IsBounded S :=
  hs.isBounded

abbrev TotalBoundednessImpliesBoundedness := @exercise_13_12_40

private theorem discreteObstruction [Infinite X] (hd : ∀ x y : X, x ≠ y → dist x y = 1) :
    Bornology.IsBounded (Set.univ : Set X) ∧ ¬ TotallyBounded (Set.univ : Set X) := by
  refine ⟨Metric.isBounded_iff.mpr ⟨1, fun x _ y _ => ?_⟩,
    fun h => Set.infinite_univ.not_finite ((exercise_13_12_39 hd _).mp h)⟩
  rcases eq_or_ne x y with rfl | h
  · simp
  · exact (hd _ _ h).le

theorem exercise_13_12_40_counterexample :
    ∃ m : MetricSpace ℝ, @Bornology.IsBounded ℝ m.toBornology univ ∧
      ¬ @TotallyBounded ℝ m.toUniformSpace univ := by
  let m := metricOfLaws exercise_13_2_1_f
  refine ⟨m, @discreteObstruction ℝ m inferInstance ?_⟩
  intro x y h
  change (if x = y then (0 : ℝ) else 1) = 1
  exact if_neg h

abbrev InfiniteUnitDiscreteSpaceIsBoundedButNotTotallyBounded :=
  exercise_13_12_40_counterexample

theorem p914_l07 (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S :=
  Metric.isCompact_iff_isClosed_bounded

abbrev EuclideanHeineBorelRecalled := @p914_l07

private theorem closedBoundedNoncompact13 (h : Bornology.IsBounded (Set.univ : Set X) ∧
    ¬ TotallyBounded (Set.univ : Set X)) :
    IsClosed (Set.univ : Set X) ∧ Bornology.IsBounded (Set.univ : Set X) ∧ ¬ IsCompact (Set.univ : Set X) :=
  ⟨isClosed_univ, h.1, fun hc => h.2 hc.totallyBounded⟩

theorem p914_l08 :
    ∃ m : MetricSpace ℝ, @IsClosed ℝ m.toUniformSpace.toTopologicalSpace univ ∧
      @Bornology.IsBounded ℝ m.toBornology univ ∧
      ¬ @IsCompact ℝ m.toUniformSpace.toTopologicalSpace univ := by
  obtain ⟨m, h⟩ := exercise_13_12_40_counterexample
  exact ⟨m, @closedBoundedNoncompact13 ℝ m h⟩

abbrev ClosedAndBoundedMayFailCompactness := p914_l08

/-- Note 365: use an actual grid. Uniform continuity here only converts
a coordinate tolerance into a Euclidean tolerance; no compactness, closure
or subsequence characterization is used. -/
theorem note_365 (S : Set (EuclideanSpace ℝ (Fin n))) (hs : Bornology.IsBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Finite ∧ S ⊆ ⋃ y ∈ F, ball y ε := by
  obtain ⟨R, hr⟩ := hs.exists_norm_le
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (PiLp.uniformContinuous_toLp 2 (fun _ : Fin n => ℝ)) ε hε
  let D : Set ℤ := Icc ⌊-R / δ⌋ ⌊R / δ⌋
  let point (z : Fin n → ↥D) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => (z i).val * δ)
  letI : Fintype ↥D := inferInstanceAs (Fintype ↥(Icc ⌊-R / δ⌋ ⌊R / δ⌋))
  refine ⟨range point, finite_range _, fun x hx => ?_⟩
  have bounds (i : Fin n) : ⌊x i / δ⌋ ∈ D := by
    have hb : |x i| ≤ R := (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le x i).trans (hr x hx))
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hb).2 hδ.le)⟩
  let z : Fin n → ↥D := fun i => ⟨⌊x i / δ⌋, bounds i⟩
  refine mem_iUnion₂.mpr ⟨point z, mem_range_self z, mem_ball.mpr ?_⟩
  apply hclose (a := WithLp.ofLp x) (b := WithLp.ofLp (point z))
  apply (dist_pi_lt_iff hδ).mpr
  intro i
  change dist (x i) ((⌊x i / δ⌋ : ℝ) * δ) < δ
  rw [Real.dist_eq, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ hδ)]
  exact Int.sub_floor_div_mul_lt _ hδ

abbrev DirectEuclideanGridNet := @note_365

theorem exercise_13_12_41 (S : Set (EuclideanSpace ℝ (Fin n))) :
    TotallyBounded S ↔ Bornology.IsBounded S := by
  rw [Metric.totallyBounded_iff]
  constructor
  · intro h
    obtain ⟨F, hf, hc⟩ := h 1 zero_lt_one
    have hb : Bornology.IsBounded (⋃ y ∈ F, ball y 1) :=
      (Bornology.isBounded_biUnion hf).mpr fun _ _ => Metric.isBounded_ball
    exact hb.subset hc
  · exact fun h _ hε => note_365 S h hε

abbrev EuclideanBoundedIffTotallyBoundedDirectly := @exercise_13_12_41

theorem p915_l22 (S : Set (EuclideanSpace ℝ (Fin n))) :
    (IsClosed S ↔ IsComplete S) ∧ (Bornology.IsBounded S ↔ TotallyBounded S) ∧
      (IsCompact S ↔ IsComplete S ∧ TotallyBounded S) :=
  ⟨⟨IsClosed.isComplete, IsComplete.isClosed⟩, (exercise_13_12_41 S).symm, p915_l25 S⟩

abbrev EuclideanHeineBorelAsCompletenessAndTotalBoundedness := @p915_l22

theorem exercise_13_12_42_uniform {f : X → Y} {S : Set X}
    (hf : UniformContinuous f) (hs : TotallyBounded S) : TotallyBounded (f '' S) :=
  hs.image hf

abbrev UniformlyContinuousImagesPreserveTotalBoundedness := @exercise_13_12_42_uniform

theorem exercise_13_12_42_isometry {f : X → Y} (hf : Isometry f) (S : Set X) :
    TotallyBounded (f '' S) ↔ TotallyBounded S :=
  totallyBounded_image_iff hf.isUniformInducing

abbrev IsometriesPreserveAndReflectTotalBoundedness := @exercise_13_12_42_isometry

private theorem openIntervalNet :
    TotallyBounded (Set.univ : Set (Ioo (-1 : ℝ) 1)) := by
  have hi : Isometry ((↑) : Ioo (-1 : ℝ) 1 → ℝ) := isometry_subtype_coe
  apply (exercise_13_12_42_isometry hi _).mp
  rw [image_univ, Subtype.range_coe]
  exact totallyBounded_Ioo _ _

theorem exercise_13_12_42_topological :
    ∃ e : Ioo (-1 : ℝ) 1 ≃ₜ ℝ, TotallyBounded (Set.univ : Set (Ioo (-1 : ℝ) 1)) ∧
      ¬ TotallyBounded (e '' univ) := by
  let e := (orderIsoIooNegOneOne ℝ).symm.toHomeomorph
  refine ⟨e, openIntervalNet, ?_⟩
  rw [image_univ, e.surjective.range_eq]
  exact fun h => NormedSpace.unbounded_univ ℝ ℝ h.isBounded

abbrev TotalBoundednessIsNotTopological := exercise_13_12_42_topological

theorem exercise_13_12_42 :
    ∃ f : Ioo (-1 : ℝ) 1 → ℝ, Continuous f ∧
      TotallyBounded (Set.univ : Set (Ioo (-1 : ℝ) 1)) ∧ ¬ TotallyBounded (f '' univ) := by
  obtain ⟨e, hs, hn⟩ := exercise_13_12_42_topological
  exact ⟨e, e.continuous, hs, hn⟩

abbrev ContinuousImagesCanLoseTotalBoundedness := exercise_13_12_42

theorem exercise_13_12_42_reflection :
    UniformContinuous (fun _ : ℝ => (0 : ℝ)) ∧
    TotallyBounded ((fun _ : ℝ => (0 : ℝ)) '' univ) ∧ ¬ TotallyBounded (Set.univ : Set ℝ) := by
  refine ⟨uniformContinuous_const, (totallyBounded_singleton (0 : ℝ)).subset ?_,
    fun h => NormedSpace.unbounded_univ ℝ ℝ h.isBounded⟩
  rintro _ ⟨x, _, rfl⟩
  exact mem_singleton _

abbrev UniformContinuityNeedNotReflectTotalBoundedness := exercise_13_12_42_reflection

theorem p914_l09 [CompleteSpace X] {S : Set X} (hc : IsClosed S) (ht : TotallyBounded S) :
    IsCompact S :=
  ht.isCompact_of_isClosed hc

abbrev ClosedAndTotallyBoundedSufficesInCompleteSpaces := @p914_l09

theorem p914_l09_counterexample :
    IsClosed (Set.univ : Set (Ioo (-1 : ℝ) 1)) ∧ TotallyBounded (Set.univ : Set (Ioo (-1 : ℝ) 1)) ∧
      ¬ IsCompact (Set.univ : Set (Ioo (-1 : ℝ) 1)) := by
  refine ⟨isClosed_univ, openIntervalNet, fun h => ?_⟩
  have hle := isCompact_Ioo_iff.mp (isCompact_iff_isCompact_univ.mpr h)
  norm_num at hle

abbrev IncompleteCityCanHaveFiniteGuardsWithoutCompactness := p914_l09_counterexample

abbrev exercise_13_12_46_a (X : Type*) [MetricSpace X] :=
  ∀ S : Set X, IsClosed S → Bornology.IsBounded S → IsCompact S
abbrev ClosedBoundedSetsCompact := exercise_13_12_46_a

abbrev exercise_13_12_46_b (X : Type*) [MetricSpace X] :=
  ∀ S : Set X, IsClosed S → Bornology.IsBounded S → TotallyBounded S
abbrev ClosedBoundedSetsTotallyBounded := exercise_13_12_46_b

abbrev exercise_13_12_46_c (X : Type*) [MetricSpace X] :=
  ∀ u : ℕ → X, Bornology.IsBounded (range u) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, Tendsto (u ∘ φ) atTop (𝓝 x)
abbrev BoundedSequencesHaveConvergentSubsequences := exercise_13_12_46_c

abbrev exercise_13_12_46_d (X : Type*) [MetricSpace X] :=
  ∀ u : ℕ → X, Bornology.IsBounded (range u) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)
abbrev BoundedSequencesHaveCauchySubsequences := exercise_13_12_46_d

theorem note_368 (X : Type*) [MetricSpace X] :
    (exercise_13_12_46_a X ↔ exercise_13_12_46_c X) ∧
    (exercise_13_12_46_b X ↔ exercise_13_12_46_d X) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ha u hu
    obtain ⟨x, _, φ, hm, ht⟩ := (ha _ isClosed_closure hu.closure).isSeqCompact
      (x := u) (fun n => subset_closure (mem_range_self n))
    exact ⟨φ, hm, x, ht⟩
  · intro hc S hs hb
    apply isCompact_iff_isSeqCompact.mpr
    intro u hu
    obtain ⟨φ, hm, x, ht⟩ := hc u (hb.subset (range_subset_iff.mpr hu))
    exact ⟨x, hs.mem_of_tendsto ht (Eventually.of_forall fun n => hu (φ n)), φ, hm, ht⟩
  · intro hb u hu
    exact (exercise_13_12_43 _).mp (hb _ isClosed_closure hu.closure) u
      (fun n => subset_closure (mem_range_self n))
  · intro hd S _ hb
    exact (exercise_13_12_43 S).mpr fun u hu => hd u (hb.subset (range_subset_iff.mpr hu))

abbrev TwoPairsOfEquivalentBoundednessTests := note_368

theorem exercise_13_12_46 (X : Type*) [MetricSpace X] :
    (exercise_13_12_46_a X ↔ exercise_13_12_46_c X) ∧
    (exercise_13_12_46_b X ↔ exercise_13_12_46_d X) ∧
    (exercise_13_12_46_a X ↔ CompleteSpace X ∧ exercise_13_12_46_b X) := by
  refine ⟨(note_368 X).1, (note_368 X).2, ⟨fun ha => ⟨?_, ?_⟩, ?_⟩⟩
  · apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨φ, hm, x, ht⟩ := (note_368 X).1.mp ha u hu.isBounded_range
    exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu hm.tendsto_atTop ht⟩
  · exact fun S hc hb => (ha S hc hb).totallyBounded
  · rintro ⟨hX, hb⟩ S hc hs
    letI := hX
    exact (hb S hc hs).isCompact_of_isClosed hc

abbrev CompletenessSeparatesTheTwoPairsOfTests := exercise_13_12_46

theorem exercise_13_12_46_counterexample :
    exercise_13_12_46_b (Ioo (-1 : ℝ) 1) ∧ ¬ exercise_13_12_46_a (Ioo (-1 : ℝ) 1) := by
  refine ⟨fun S _ _ => openIntervalNet.subset (subset_univ S), fun ha => ?_⟩
  exact p914_l09_counterexample.2.2 (ha _ isClosed_univ openIntervalNet.isBounded)

abbrev WeakerPairDoesNotImplyStrongerPair := exercise_13_12_46_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter13
