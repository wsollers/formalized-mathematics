import Wilansky.TopologyForAnalysis.Chapter09.Countable
import Wilansky.TopologyForAnalysis.Chapter08.Rows
import Wilansky.TopologyForAnalysis.Chapter08.BoundaryExamples
import Mathlib.Logic.Denumerable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace OnePoint Chapter02 Chapter05 Chapter08

theorem problem_9_3_106 :
    Countable Rows ∧ Infinite Rows ∧ LocallyCompactSpace Rows ∧ RegularSpace Rows ∧
    {p : Rows | IsOpen {p}}.Infinite ∧ {p : Rows | ¬ IsOpen {p}}.Infinite := by
  haveI : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, problem_9_3_105_corrected, ?_⟩
  have injective : Function.Injective (fun n : ℕ => (n,(∞ : OnePoint ℕ))) :=
    fun _ _ same => congrArg Prod.fst same
  apply (infinite_range_of_injective injective).mono
  rintro _ ⟨n, rfl⟩ isolated
  have opened : IsOpen ({∞} : Set (OnePoint ℕ)) := by
    simpa [Set.preimage] using isolated.preimage
      (show Continuous (Prod.mk n : OnePoint ℕ → Rows) from continuous_const.prodMk continuous_id)
  obtain ⟨_, same, member⟩ := dense_iff_inter_open.mp OnePoint.denseRange_coe
    _ opened (singleton_nonempty _)
  exact infty_notMem_range_coe ((show _ = (∞ : OnePoint ℕ) from same) ▸ member)
abbrev CountableRegularRowsHaveInfinitelyManyPointsOfBothKinds := problem_9_3_106

variable {X : Type*} [TopologicalSpace X]

theorem isOpenSingletonInSubspace {U : Set X} (y : U) (opened : IsOpen {y.val}) : IsOpen {y} := by
  have trace : (Subtype.val : U → X) ⁻¹' {y.val} = {y} := by
    ext z
    exact Subtype.ext_iff.symm
  rw [← trace]
  exact opened.preimage continuous_subtype_val

variable [T2Space X] [Countable X] {x : X}

private theorem isolatedPart (others : ∀ y, y ≠ x → IsOpen {y}) {U : Set X} (away : x ∉ U) :
    DiscreteTopology U := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro y
  have different : y.val ≠ x := fun same => away (same ▸ y.property)
  exact isOpenSingletonInSubspace y (others _ different)

theorem problem_9_3_107 [CompactSpace X] (limit : ¬ IsOpen {x})
    (others : ∀ y, y ≠ x → IsOpen {y}) : Nonempty (X ≃ₜ OnePoint ℕ) := by
  let D := ({x}ᶜ : Set X)
  haveI : DiscreteTopology D := isolatedPart others (fun hit => hit rfl)
  have infinite : D.Infinite := fun finite => limit (by
    simpa [D] using finite.isClosed.isOpen_compl)
  haveI := infinite.to_subtype
  obtain ⟨enumerate⟩ := (inferInstance : Nonempty (↥D ≃ ℕ))
  let collapse : OnePoint D ≃ₜ X :=
    equivOfIsEmbeddingOfRangeEq x Subtype.val IsEmbedding.subtypeVal Subtype.range_coe
  exact ⟨collapse.symm.trans enumerate.toHomeomorphOfDiscrete.onePointCongr⟩
abbrev CompactCountableSingleLimitClassification := @problem_9_3_107

theorem problem_9_3_107_line [CompactSpace X] (limit : ¬ IsOpen {x})
    (others : ∀ y, y ≠ x → IsOpen {y}) : ∃ e : X → ℝ, IsEmbedding e := by
  obtain ⟨change⟩ := problem_9_3_107 limit others
  obtain ⟨_, embedding, _⟩ := example_8_1_3_discrete
  exact ⟨_, embedding.comp change.isEmbedding⟩
abbrev CompactSingleLimitEmbedsInRealLine := @problem_9_3_107_line

theorem problem_9_3_108 [LocallyCompactSpace X] (noncompact : ¬ CompactSpace X)
    (limit : ¬ IsOpen {x}) (others : ∀ y, y ≠ x → IsOpen {y}) :
    Nonempty (X ≃ₜ OnePoint ℕ ⊕ ℕ) := by
  classical
  obtain ⟨K, compact, near⟩ := exists_compact_mem_nhds x
  have member : x ∈ K := mem_of_mem_nhds near
  have opened : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro y inside
    by_cases same : y = x
    · exact same.symm ▸ near
    exact Filter.mem_of_superset ((others _ same).mem_nhds rfl) (singleton_subset_iff.mpr inside)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let p : K := ⟨x, member⟩
  have limitK : ¬ IsOpen {p} := fun isolated => limit (by
    simpa [p] using opened.isOpenMap_subtype_val _ isolated)
  have othersK (y : K) (different : y ≠ p) : IsOpen {y} := by
    have apart : y.val ≠ x := fun same => different (Subtype.ext same)
    exact isOpenSingletonInSubspace y (others _ apart)
  obtain ⟨seq⟩ := problem_9_3_107 limitK othersK
  haveI : DiscreteTopology (↥Kᶜ) := isolatedPart others (not_not.mpr member)
  have infinite : Kᶜ.Infinite := fun finite => noncompact (isCompact_univ_iff.mp (by
    simpa only [union_compl_self] using compact.union finite.isCompact))
  haveI := infinite.to_subtype
  obtain ⟨enumerate⟩ := (inferInstance : Nonempty (↥Kᶜ ≃ ℕ))
  let split : (↥K ⊕ ↥Kᶜ) ≃ₜ X :=
    (Equiv.sumCompl (fun y => y ∈ K)).toHomeomorphOfContinuousOpen
      (continuous_subtype_val.sumElim continuous_subtype_val)
      (opened.isOpenMap_subtype_val.sumElim compact.isClosed.isOpen_compl.isOpenMap_subtype_val)
  exact ⟨split.symm.trans (seq.sumCongr enumerate.toHomeomorphOfDiscrete)⟩
abbrev LocallyCompactNoncompactSingleLimitClassification := @problem_9_3_108

theorem problem_9_3_108_line [LocallyCompactSpace X] (noncompact : ¬ CompactSpace X)
    (limit : ¬ IsOpen {x}) (others : ∀ y, y ≠ x → IsOpen {y}) :
    ∃ e : X → ℝ, IsEmbedding e ∧
      range e = insert 0 (range reciprocal) ∪ range (fun n : ℕ => (n:ℝ) + 2) := by
  obtain ⟨change⟩ := problem_9_3_108 noncompact limit others
  obtain ⟨curve, embedded, origin, values⟩ := example_8_1_3_discrete
  let tail := fun n : ℕ => (n:ℝ) + 2
  have tailEmbedded : IsEmbedding tail := by
    have raw : IsEmbedding ((↑) : ℕ → ℝ) := by
      simpa [Function.comp_def] using Rat.isEmbedding_coe_real.comp
        Nat.isClosedEmbedding_coe_rat.isEmbedding
    exact (Homeomorph.addRight (2:ℝ)).isEmbedding.comp raw
  have below : range curve ⊆ Iic 1 := by
    rintro _ ⟨p, rfl⟩
    induction p using OnePoint.rec with
    | infty => rw [origin]; exact mem_Iic.mpr zero_le_one
    | coe n =>
      rw [values]
      exact (reciprocalDecreases.antitone (Nat.zero_le n)).trans (by norm_num [reciprocal])
  have above : range tail ⊆ Ici 2 := by
    rintro _ ⟨n, rfl⟩
    exact mem_Ici.mpr (le_add_of_nonneg_left (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  have separate : Disjoint (closure (range curve)) (closure (range tail)) :=
    disjoint_left.mpr fun _ left right => (by
      have upper := mem_Iic.mp (closure_minimal below isClosed_Iic left)
      have lower := mem_Ici.mp (closure_minimal above isClosed_Ici right)
      linarith)
  refine ⟨Sum.elim curve tail ∘ change, (embedded.sumElim tailEmbedded
    (separate.mono_right subset_closure) (separate.mono_left subset_closure)).comp
      change.isEmbedding, ?_⟩
  rw [range_comp, change.surjective.range_eq, image_univ]
  ext t
  constructor
  · rintro ⟨(p | n), rfl⟩
    · induction p using OnePoint.rec with
      | infty => exact .inl (.inl origin)
      | coe n => exact .inl (.inr ⟨n, (values n).symm⟩)
    · exact .inr ⟨n, rfl⟩
  · rintro ((rfl | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · exact ⟨.inl ∞, origin⟩
    · exact ⟨.inl (↑n), values n⟩
    · exact ⟨.inr n, rfl⟩
abbrev LocallyCompactSingleLimitAsReciprocalsAndIntegers := @problem_9_3_108_line

theorem problem_9_3_121_kc :
    ∃ Y : Type, ∃ _ : TopologicalSpace Y, CompactSpace Y ∧ CompactSetsClosed Y ∧
      ∃ f : ℚ → Y, Function.Bijective f ∧ Continuous f ∧ ¬ IsEmbedding f := by
  let Y := NoPointExtension (0:ℚ)
  have kc : CompactSetsClosed Y := problem_8_1_204_b.mp problem_8_1_119
  have one := (problem_8_1_121_puncture (0:ℚ)).2
  refine ⟨Y, inferInstance, inferInstance, kc, restore 0, one,
    problem_8_1_121_corrected example_5_4_4_a 0, fun embedded => ?_⟩
  haveI : CompactSpace ℚ := (embedded.toHomeomorphOfSurjective one.2).symm.surjective.compactSpace
    (embedded.toHomeomorphOfSurjective one.2).symm.continuous
  exact example_9_3_1_rationals inferInstance
abbrev RationalsHaveStrictCompactKCCoarsening := problem_9_3_121_kc

end Wilansky.TopologyForAnalysis.Chapter09
