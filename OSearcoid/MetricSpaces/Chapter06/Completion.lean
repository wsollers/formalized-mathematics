import OSearcoid.MetricSpaces.Chapter06.Cauchy
import OSearcoid.MetricSpaces.Chapter04.Completeness

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Set Filter Metric Chapter02 Chapter04
open scoped Topology ENNReal
universe u
variable {X : Type u} [MetricSpace X] {x : ℕ → X}

theorem p116_l14 (x : ℕ → X) : Nest (range (SequenceTail x)) := by
  refine ⟨range_nonempty _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨x n, mem_image_of_mem x (mem_Ici.mpr (le_refl n))⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact (le_total n m).imp (laterTail x) (laterTail x)
abbrev SequenceTailsFormANonemptyNest := @p116_l14

theorem p116_l15 (cauchy : CauchySeq x) : Shrinks (range (SequenceTail x)) := by
  unfold Shrinks
  by_contra nonzero
  obtain ⟨r, _, above, below⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (bot_lt_iff_ne_bot.mpr nonzero)
  obtain ⟨k, near⟩ := Metric.cauchySeq_iff.mp cauchy r (ENNReal.ofReal_pos.mp above)
  have small : ediam (SequenceTail x k) ≤ ENNReal.ofReal r := by
    apply ediam_le
    rintro _ ⟨m, later, rfl⟩ _ ⟨n, later', rfl⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (near m later n later').le
  exact below.not_ge ((iInf₂_le _ (mem_range_self k)).trans small)
abbrev CauchyTailDiametersHaveZeroInfimum := @p116_l15

theorem p116_l14_closed (cauchy : CauchySeq x) (divergent : ¬ ∃ z, Tendsto x atTop (𝓝 z)) :
    ∀ A ∈ range (SequenceTail x), IsClosed A := by
  rintro _ ⟨m, rfl⟩
  exact corollary_6_8_4 cauchy divergent (image_subset_range x _)
abbrev DivergentCauchyTailsAreClosed := @p116_l14_closed

theorem p116_l16 (cauchy : CauchySeq x) (divergent : ¬ ∃ z, Tendsto x atTop (𝓝 z)) :
    (¬ ∃ z, {n | x n = z}.Infinite) ∧ ⋂₀ range (SequenceTail x) = ∅ ∧
    commonLimits (range (SequenceTail x)) = ∅ := by
  have absent : ¬ ∃ z, subsequenceLimit x z := mt (theorem_6_8_3 cauchy).mpr divergent
  have empty : commonLimits (range (SequenceTail x)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z member
    exact absent ⟨z, theorem_6_7_2_iii.mpr fun m =>
      mem_iInter₂.mp member _ (mem_range_self m)⟩
  refine ⟨fun ⟨z, repeated⟩ => absent ⟨z, theorem_6_7_2_v.mpr (Or.inl repeated)⟩, ?_, empty⟩
  rw [← empty]
  ext z
  simp only [commonLimits, mem_sInter, mem_iInter]
  exact forall_congr' fun A => forall_congr' fun member =>
    by rw [(p116_l14_closed cauchy divergent A member).closure_eq]
abbrev NoInfiniteRepetitionOrCommonTailPointForDivergentCauchy := @p116_l16

theorem theorem_6_11_1 (cauchy : CauchySeq x) (divergent : ¬ ∃ z, Tendsto x atTop (𝓝 z)) :
    ∃ space : MetricSpace (Option X),
      letI := space
      Isometry (some : X → Option X) ∧ Tendsto (some ∘ x) atTop (𝓝 none) := by
  obtain ⟨space, copy, _, traces, _⟩ := theorem_4_7_1 (p116_l14 x) (p116_l15 cauchy)
    (p116_l16 cauchy divergent).2.2
  letI := space
  refine ⟨space, copy, p111_l34 (theorem_6_9_1_i copy cauchy) (theorem_6_7_2_iii.mpr ?_)⟩
  intro m
  have tail : SequenceTail (some ∘ x) m = some '' SequenceTail x m :=
    (Set.image_image some x (Ici m)).symm
  rw [tail, traces (SequenceTail x m) (mem_range_self m)]
  exact mem_insert _ _
abbrev OneNewPointSuppliesTheMissingCauchyLimit := @theorem_6_11_1

theorem p116_l18 (cauchy : CauchySeq x) (divergent : ¬ ∃ z, Tendsto x atTop (𝓝 z)) :
    ∃ space : MetricSpace (Option X),
      letI := space
      Isometry (some : X → Option X) ∧ none ∈ closure (range (some ∘ x)) ∧
      none ∈ AccumulationPoints (range (some ∘ x)) ∧ subsequenceLimit (some ∘ x) none := by
  obtain ⟨space, copy, limit⟩ := theorem_6_11_1 cauchy divergent
  letI := space
  have subsequence : subsequenceLimit (some ∘ x) none := ⟨id, strictMono_id, limit⟩
  have zero := exercise_6_11 subsequence
  exact ⟨space, copy, mem_closure_iff_infEDist_zero.mpr zero,
    (theorem_2_6_4_i (by simp [Function.comp_def])).mpr zero, subsequence⟩
abbrev AddedPointAccumulatesTheRangeAndIsASubsequenceLimit := @p116_l18

theorem p116_l42 (X : Type u) [MetricSpace X] :
    ∃ (Y : Type u) (space : MetricSpace Y) (embedding : X → Y),
      letI := space
      Isometry embedding ∧ DenseRange embedding ∧ CompleteSpace Y ∧
      (∀ x : ℕ → X, CauchySeq x → ∃ z, Tendsto (embedding ∘ x) atTop (𝓝 z)) ∧
      (∀ S : Set Y, range embedding ⊆ S → IsComplete S → S = univ) := by
  let embedding : X → UniformSpace.Completion X := (↑)
  have copy : Isometry embedding := UniformSpace.Completion.coe_isometry
  have dense : DenseRange embedding := UniformSpace.Completion.denseRange_coe
  refine ⟨_, inferInstance, embedding, copy, dense, inferInstance, ?_, ?_⟩
  · exact fun _ cauchy => cauchySeq_tendsto_of_complete (theorem_6_9_1_i copy cauchy)
  exact fun _ contains complete => eq_univ_of_forall fun z =>
    closure_minimal contains complete.isClosed (dense z)
abbrev DenseCompletionAddsNoDispensablePoints := @p116_l42

theorem theorem_6_11_3 (X : Type u) [MetricSpace X] :
    UniversallyClosed (X := X) ↔ ∀ x : ℕ → X, CauchySeq x → ∃ z, Tendsto x atTop (𝓝 z) := by
  rw [universalIffComplete]
  refine ⟨?_, Metric.complete_of_cauchySeq_tendsto⟩
  intro complete x cauchy
  letI := complete
  exact cauchySeq_tendsto_of_complete cauchy
abbrev UniversalClosednessIsSequentialCompleteness := @theorem_6_11_3

end OSearcoid.MetricSpaces.Chapter06
