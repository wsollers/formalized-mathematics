import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Sequences

/-! §11.8, PDF 701–702. Index zero is the first term. An accumulation point
of a subset need not belong to that subset; the required membership is in `E`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology

variable {n : ℕ} {E : Set (Rn n)}

theorem definition_11_43 (E : Set (Rn n)) :
    IsCompact E ↔ ∀ ⦃u : ℕ → Rn n⦄, (∀ k, u k ∈ E) →
      ∃ x ∈ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  isCompact_iff_isSeqCompact

abbrev EuclideanCompactnessBySubsequences := @definition_11_43

theorem theorem_11_44 (E : Set (Rn n)) :
    IsCompact E ↔ IsClosed E ∧ Bornology.IsBounded E :=
  Metric.isCompact_iff_isClosed_bounded

abbrev EuclideanCompactIffClosedAndBounded := @theorem_11_44

theorem p702_l08 (hc : IsClosed E) (hb : Bornology.IsBounded E)
    {u : ℕ → Rn n} (hu : ∀ k, u k ∈ E) :
    ∃ x ∈ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  ((theorem_11_44 E).mpr ⟨hc, hb⟩).isSeqCompact hu

abbrev ClosedBoundedSetsRetainSubsequenceLimits := @p702_l08

theorem p702_l09_counterexample :
    let E : Set (Rn 1) := {0}
    let u : ℕ → Rn 1 := fun _ => 0
    IsClosed E ∧ Bornology.IsBounded E ∧ (∀ k, u k ∈ E) ∧
      Tendsto (u ∘ id) atTop (𝓝 0) ∧ ¬ AccPt (0 : Rn 1) (𝓟 E) := by
  refine ⟨isClosed_singleton, isCompact_singleton.isBounded, fun _ => rfl,
    tendsto_const_nhds, ?_⟩
  intro ha
  obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.mp ha univ univ_mem
  exact hne (mem_singleton_iff.mp hy.2)

abbrev ConstantSequenceNeedNotAccumulate := p702_l09_counterexample

theorem p702_l09_corrected {u : ℕ → Rn n} {x : Rn n} (hu : ∀ k, u k ∈ E)
    (ht : Tendsto u atTop (𝓝 x)) :
    x ∈ closure E ∧ (x ∈ E ∨ AccPt x (𝓟 E)) ∧ (IsClosed E → x ∈ E) := by
  have hx : x ∈ closure E := mem_closure_iff_seq_limit.mpr ⟨u, hu, ht⟩
  exact ⟨hx, clusterPt_principal.mp (mem_closure_iff_clusterPt.mp hx),
    fun hc => hc.isSeqClosed hu ht⟩

abbrev SequenceLimitsLieInTheClosure := @p702_l09_corrected

theorem p702_l11 (hc : ¬ IsClosed E) :
    ∃ x ∉ E, AccPt x (𝓟 E) ∧ ∃ u : ℕ → Rn n, (∀ k, u k ∈ E) ∧
      Tendsto u atTop (𝓝 x) ∧ ∀ φ : ℕ → ℕ, StrictMono φ →
        Tendsto (u ∘ φ) atTop (𝓝 x) ∧ ∀ y ∈ E, ¬ Tendsto (u ∘ φ) atTop (𝓝 y) := by
  rw [isClosed_iff_accPt] at hc
  obtain ⟨x, h⟩ := not_forall.mp hc
  obtain ⟨ha, hx⟩ := Classical.not_imp.mp h
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp ha.clusterPt.mem_closure
  refine ⟨x, hx, ha, u, hu, ht, fun φ hφ => ?_⟩
  have hsub := ht.comp hφ.tendsto_atTop
  exact ⟨hsub, fun y hy hy' => hx ((tendsto_nhds_unique hy' hsub) ▸ hy)⟩

abbrev NonclosedSetsLoseEverySubsequenceOfSomeSequence := @p702_l11

theorem p702_l15 (hb : ¬ Bornology.IsBounded E) :
    ∃ u : ℕ → Rn n, (∀ k, u k ∈ E ∧ (k : ℝ) + 1 ≤ ‖u k‖) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x, ¬ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  have h : ∀ k : ℕ, ∃ x ∈ E, (k : ℝ) + 1 ≤ ‖x‖ := by
    intro k
    by_contra hn
    exact hb (isBounded_iff_forall_norm_le.mpr ⟨(k : ℝ) + 1,
      fun x hx => le_of_not_gt fun hlt => hn ⟨x, hx, hlt.le⟩⟩)
  choose u hu hnorm using h
  refine ⟨u, fun k => ⟨hu k, hnorm k⟩, ?_⟩
  intro φ hφ x ht
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hk' : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hφ.le_apply
  exact hk.not_ge (hk'.trans ((le_add_of_nonneg_right zero_le_one).trans
    ((hnorm (φ k)).trans (hC _ (mem_range_self k)))))

abbrev UnboundedSetsHaveSequencesEscapingEverySubsequenceLimit := @p702_l15

universe u

theorem corollary_11_45 (E : Set (Rn n)) :
    IsClosed E ∧ Bornology.IsBounded E ↔
      ∀ B ⊆ E, B.Infinite → ∃ x ∈ E, AccPt x (𝓟 B) :=
  (theorem_11_44 E).symm.trans (isCompact_iff_isSeqCompact.trans
    (isCountablyCompact_iff_isSeqCompact.symm.trans
      isCountablyCompact_iff_infinite_subset_has_accPt))

abbrev EuclideanBolzanoWeierstrassProperty := @corollary_11_45

abbrev exercise_11_8_1 := @corollary_11_45

abbrev InfiniteSubsetsTestClosednessAndBoundedness := @exercise_11_8_1

abbrev exercise_11_8_2_cover {X : Type u} [TopologicalSpace X] (E : Set X)
    {ι : Type u} (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ E ⊆ ⋃ i, U i

abbrev OpenFamilyCover := @exercise_11_8_2_cover

abbrev exercise_11_8_2_property {X : Type u} [TopologicalSpace X] (E : Set X) : Prop :=
  ∀ {ι : Type u} (U : ι → Set X), exercise_11_8_2_cover E U →
    ∃ I : Finset ι, E ⊆ ⋃ i ∈ I, U i

abbrev FiniteSubcoverProperty := @exercise_11_8_2_property

theorem p702_l20 {X : Type u} [TopologicalSpace X] (E : Set X) :
    IsCompact E ↔ exercise_11_8_2_property E := by
  constructor
  · intro hc ι U hU
    exact hc.elim_finite_subcover U hU.1 hU.2
  · intro h
    exact isCompact_of_finite_subcover fun U ho hu => h U ⟨ho, hu⟩

abbrev CompactIffFiniteOpenSubcovers := @p702_l20

theorem exercise_11_8_2 (E : Set (Rn n)) :
    exercise_11_8_2_property E ↔ IsClosed E ∧ Bornology.IsBounded E :=
  (p702_l20 E).symm.trans (theorem_11_44 E)

abbrev HeineBorelInEuclideanSpace := @exercise_11_8_2

theorem note_272 {X : Type u} [MetricSpace X] (E : Set X) :
    (∀ B ⊆ E, B.Infinite → ∃ x ∈ E, AccPt x (𝓟 B)) ↔ exercise_11_8_2_property E :=
  isCountablyCompact_iff_infinite_subset_has_accPt.symm.trans
    (isCountablyCompact_iff_isSeqCompact.trans
      (isCompact_iff_isSeqCompact.symm.trans (p702_l20 E)))

abbrev MetricBolzanoWeierstrassIffHeineBorel := @note_272

theorem p701_l31 (A : Set ℝ) :
    (IsCompact A ↔ IsClosed A ∧ Bornology.IsBounded A) ∧
    (IsCompact A ↔ ∀ B ⊆ A, B.Infinite → ∃ x ∈ A, AccPt x (𝓟 B)) ∧
    (exercise_11_8_2_property A ↔ Chapter04.HeineBorelProperty A) :=
  ⟨Metric.isCompact_iff_isClosed_bounded, (p702_l20 A).trans (note_272 A).symm,
    (p702_l20 A).symm.trans (Chapter04.p274_l10 A).2.2⟩

abbrev RealCompactnessTestsAndIntervalCoverAgreement := p701_l31

end Bruckner.ElementaryRealAnalysis.Chapter11
