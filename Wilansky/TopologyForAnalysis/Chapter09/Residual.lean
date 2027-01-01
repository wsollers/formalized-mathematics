import Wilansky.TopologyForAnalysis.Chapter09.Category
import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace Filter Chapter02 Chapter05 Chapter08
open scoped ENNReal
variable {X : Type*} [TopologicalSpace X] {S : Set X}

theorem problem_9_3_117 [BaireSpace X] (large : ResidualSet S) : BaireSpace S := by
  have dense := dense_of_mem_residual large
  constructor
  intro G opened crowded
  choose U openU denseU trace using fun n =>
    exists_open_dense_of_open_dense_subtype dense (opened n) (crowded n)
  have common : Dense (S ∩ ⋂ n, U n) :=
    dense_of_mem_residual (inter_mem large
      (residual_of_dense_Gδ (IsGδ.iInter_of_isOpen openU)
        (dense_iInter_of_isOpen_nat openU denseU)))
  rw [← dense.isDenseInducing_val.dense_image]
  apply common.mono
  rintro x ⟨belongs, all⟩
  refine ⟨⟨x, belongs⟩, mem_iInter.mpr fun n => ?_, rfl⟩
  rw [← trace]
  exact mem_iInter.mp all n
abbrev ResidualSubspacesBaire := @problem_9_3_117

theorem problem_9_3_118_dense [BaireSpace X] (delta : IsGδ S) (dense : Dense S) :
    BaireSpace S := problem_9_3_117 (problem_9_3_10 dense delta)
abbrev DenseGDeltaSubspacesBaire := @problem_9_3_118_dense

theorem problem_9_3_118_complete {M : Type*} [PseudoMetricSpace M] [CompleteSpace M]
    {A : Set M} (delta : IsGδ A) : BaireSpace A := by
  haveI := problem_9_1_204 delta
  infer_instance
abbrev CompleteAmbientGDeltaBaire := @problem_9_3_118_complete

theorem problem_9_3_120 (complete : CechComplete X) : BaireSpace X := by
  obtain ⟨K, topology, compact, separated, f, embedding, delta⟩ := complete
  haveI := delta.baireSpace_of_t2Space_locallyCompactSpace
  exact embedding.toHomeomorph.isOpenEmbedding.baireSpace
abbrev CechCompleteSpacesBaire := @problem_9_3_120

theorem problem_9_3_122 [LocallyCompactSpace X] [T2Space X] :
    ResidualSet (range (eta (X := X))) ∧ IsNowhereDense (range (eta (X := X)))ᶜ := by
  haveI : T35Space X := @T35Space.mk X _ inferInstance p157_l11.2
  have opened := theorem_8_4_1 (p172_l10 (X := X))
  exact ⟨residual_of_dense_open opened etaDense,
    (isClosed_isNowhereDense_iff_compl.mpr (by rw [compl_compl]; exact ⟨opened, etaDense⟩)).2⟩
abbrev LocallyCompactCopyResidualInBeta := @problem_9_3_122

theorem problem_9_3_123_irrationals :
    ResidualSet (range (eta (X := ↥((range ((↑) : ℚ → ℝ))ᶜ : Set ℝ)))) := by
  let J := (range ((↑) : ℚ → ℝ))ᶜ
  haveI : TopologicallyComplete J := problem_9_1_205
  apply problem_9_3_10 etaDense
  apply @completeImageDelta ↥J (Beta ↥J) (completelyPseudoMetrizableMetric ↥J)
    (complete_completelyPseudoMetrizableMetric ↥J) _ _ eta etaEmbedding
  rw [etaDense.closure_range]
  exact isOpen_univ.isGδ
abbrev IrrationalsResidualInBeta := problem_9_3_123_irrationals

theorem problem_9_3_123_rationals :
    ¬ ResidualSet (range (eta (X := ℚ))) ∧ ResidualSet (range (eta (X := ℚ)))ᶜ := by
  have small : IsMeagre (range (eta (X := ℚ))) := by
    simpa only [image_univ] using etaEmbedding.isInducing.isMeagre_image rationalSmall
  haveI := Nonempty.intro (eta (0 : ℚ))
  exact ⟨fun large => not_isMeagre_of_mem_residual large small, small⟩
abbrev RationalRemainderResidualInBeta := problem_9_3_123_rationals

theorem problem_9_3_110 : ¬ IsSigmaCompact ((range ((↑) : ℚ → ℝ))ᶜ : Set ℝ) := by
  rintro ⟨K, compact, union⟩
  apply problem_9_3_11
  rw [← compl_compl (range ((↑) : ℚ → ℝ)), ← union, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (compact n).isClosed.isOpen_compl
abbrev IrrationalsNotSigmaCompact := problem_9_3_110

theorem problem_9_3_111_general [T1Space X] [Nonempty X] [BaireSpace X]
    (crowded : ∀ x : X, ¬ IsOpen {x}) : ¬ Countable X := by
  intro countable
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
    (countableSmall countable_univ fun x _ => crowded x)
abbrev CrowdedInhabitedBaireTOneUncountable := @problem_9_3_111_general

-- `P.Nonempty` added because of Errata Wilansky-060.
theorem problem_9_3_111_corrected {M : Type*} [MetricSpace M] [CompleteSpace M]
    {P : Set M} (perfect : Perfect P) (inhabited : P.Nonempty) : ¬ P.Countable := by
  haveI : Nonempty P := inhabited.to_subtype
  haveI := perfect.closed.isComplete.completeSpace_coe
  intro small
  apply problem_9_3_111_general (X := ↥P) _ small.to_subtype
  intro x opened
  obtain ⟨U, openU, trace⟩ := isOpen_induced_iff.mp opened
  have member : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U by rw [trace]; exact rfl
  obtain ⟨y, ⟨inside, belongs⟩, different⟩ := preperfect_iff_nhds.mp perfect.acc x.val
    x.property U (openU.mem_nhds member)
  exact different (congrArg Subtype.val (show (⟨y, belongs⟩ : P) ∈ ({x} : Set P) by
    rw [← trace]; exact inside))
abbrev NonemptyPerfectCompleteUncountable := @problem_9_3_111_corrected

theorem problem_9_3_111_counterexample : Perfect (∅ : Set ℝ) ∧ (∅ : Set ℝ).Countable :=
  ⟨⟨isClosed_empty, fun _ impossible => impossible.elim⟩, countable_empty⟩
abbrev EmptyPerfectSetCountable := problem_9_3_111_counterexample

theorem problem_9_3_114 : ¬ Countable ℝ := by
  intro countable
  have small : IsMeagre (univ : Set ℝ) := countableSmall countable_univ
    fun x _ => dense_compl_singleton_iff_not_open.mp (dense_compl_singleton x)
  exact (theorem_9_3_5 (M := ℝ)).elim (fun empty => empty.false 0) (fun large => large small)
abbrev RealUncountabilityByCategory := problem_9_3_114

theorem problem_9_3_115 : ¬ @IsSigmaCompact ℝ RightHalfOpenTopology univ := by
  rintro ⟨K, compact, cover⟩
  have small (n : ℕ) : IsNowhereDense (K n) := by
    have ordinary : IsCompact (K n) := by
      simpa only [Set.image_id] using
        @IsCompact.image ℝ ℝ RightHalfOpenTopology inferInstance (K n) id (compact n)
          (continuous_id_of_le p044_l13.le)
    rw [ordinary.isClosed.isNowhereDense_iff]
    apply eq_empty_iff_forall_notMem.mpr
    intro x inside
    exact (eq_empty_iff_forall_notMem.mp (problem_5_4_205_b (compact n)) x)
      (@interior_maximal ℝ RightHalfOpenTopology _ _
        (show interior (K n) ⊆ K n from interior_subset) (p044_l13.le _ isOpen_interior) x inside)
  have negligible := isMeagre_iUnion fun n => (small n).isMeagre
  rw [cover] at negligible
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty negligible
abbrev RightHalfOpenLineNotSigmaCompact := problem_9_3_115

open MeasureTheory in
theorem problem_9_3_116 :
    ∃ S : Set unitInterval, ResidualSet S ∧ volume (Subtype.val '' S : Set ℝ) = 0 := by
  obtain ⟨D, small, dense⟩ := exists_countable_dense unitInterval
  have null : volume (Subtype.val '' D : Set ℝ) = 0 := (small.image _).measure_zero _
  let bound (n : ℕ) := ENNReal.ofReal (1 / ((n:ℝ) + 1))
  have positive (n : ℕ) : volume (Subtype.val '' D : Set ℝ) < bound n := by
    rw [null]; unfold bound; positivity
  choose U covers opened estimate using fun n =>
    (Subtype.val '' D : Set ℝ).exists_isOpen_lt_of_lt (bound n) (positive n)
  let trace (n : ℕ) := (Subtype.val : unitInterval → ℝ) ⁻¹' U n
  have openTrace (n : ℕ) : IsOpen (trace n) := (opened n).preimage continuous_subtype_val
  have denseTrace (n : ℕ) : Dense (trace n) :=
    dense.mono fun _ member => covers n (mem_image_of_mem _ member)
  refine ⟨⋂ n, trace n, problem_9_3_10 (dense_iInter_of_isOpen_nat openTrace denseTrace)
    (IsGδ.iInter_of_isOpen openTrace), ?_⟩
  have vanishes : Tendsto bound atTop (𝓝 0) := by
    simpa [bound, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_antisymm (ge_of_tendsto vanishes (Eventually.of_forall fun n =>
    (measure_mono (image_subset_iff.mpr (iInter_subset trace n))).trans (estimate n).le)) bot_le
abbrev ResidualNullSubsetOfSegment := problem_9_3_116

end Wilansky.TopologyForAnalysis.Chapter09
