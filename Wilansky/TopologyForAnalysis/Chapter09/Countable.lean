import Wilansky.TopologyForAnalysis.Chapter09.Residual
import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples
import Wilansky.TopologyForAnalysis.Chapter06.CountableMatching
import Wilansky.TopologyForAnalysis.Chapter06.BinaryCodes

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace OnePoint Chapter02 Chapter04 Chapter05 Chapter08
variable {X : Type*} [TopologicalSpace X]

-- `[T1Space X]` added because of Errata Wilansky-059.
theorem problem_9_3_105_corrected [T1Space X] [Countable X] [Infinite X] [BaireSpace X] :
    {x : X | IsOpen {x}}.Infinite := by
  intro finite
  have large := not_isMeagre_of_isOpen finite.isClosed.isOpen_compl finite.infinite_compl.nonempty
  exact large (countableSmall (to_countable _) fun _ absent => absent)
abbrev CountableInfiniteBaireTOneInfinitelyManyIsolated := @problem_9_3_105_corrected

theorem problem_9_3_105_counterexample :
    @LocallyCompactSpace ℕ ⊤ ∧ @RegularSpace ℕ ⊤ ∧ ∀ n : ℕ, ¬ IsOpen[⊤] {n} := by
  letI : TopologicalSpace ℕ := ⊤
  haveI : IndiscreteTopology ℕ := ⟨rfl⟩
  refine ⟨inferInstance, inferInstance, fun n opened => ?_⟩
  rcases (isOpen_top_iff _).mp opened with empty | full
  · exact singleton_ne_empty n empty
  · exact Nat.succ_ne_self n (show n+1 ∈ ({n} : Set ℕ) by rw [full]; trivial)
abbrev RegularWithoutSeparationMayLackIsolatedPoints := problem_9_3_105_counterexample

theorem problem_9_3_105_kc [LocallyCompactSpace X] [Countable X] [Infinite X]
    (kc : CompactSetsClosed X) : {x : X | IsOpen {x}}.Infinite := by
  haveI := problem_8_1_7 kc
  exact problem_9_3_105_corrected
abbrev LocallyCompactCountableKCManyIsolated := @problem_9_3_105_kc

theorem problem_9_3_105_cofinite : @LocallyCompactSpace ℕ .cofinite ∧
    @T1Space ℕ .cofinite ∧ ∀ n : ℕ, ¬ IsOpen[.cofinite] {n} := by
  letI : TopologicalSpace ℕ := .cofinite
  refine ⟨⟨fun _ U near => ⟨U, near, Subset.rfl, problem_5_4_14 U⟩⟩,
    p067_l08 _, fun n opened => ?_⟩
  exact (finite_singleton n).infinite_compl
    (((example_2_1_3 _).mp opened).resolve_left (singleton_ne_empty n))
abbrev CofiniteNaturalsLocallyCompactNoIsolated := problem_9_3_105_cofinite

theorem problem_9_3_112 (A : Type*) :
    @BaireSpace A .cofinite ↔ Finite A ∨ Uncountable A := by
  letI : TopologicalSpace A := .cofinite
  haveI : T1Space A := p067_l08 A
  constructor
  · intro baire
    cases finite_or_infinite A with
    | inl finite => exact Or.inl finite
    | inr infinite =>
      right
      apply not_countable_iff.mp
      intro countable
      obtain ⟨x, opened⟩ := (problem_9_3_105_corrected (X := A)).nonempty
      exact (finite_singleton x).infinite_compl
        (((example_2_1_3 _).mp opened).resolve_left (singleton_ne_empty x))
  · rintro (finite | uncountable)
    · exact problem_9_3_14
    · constructor
      intro G opened dense
      apply dense_iff_inter_open.mpr
      intro U openU inhabited
      have small : (Uᶜ ∪ ⋃ n, (G n)ᶜ).Countable :=
        (((example_2_1_3 U).mp openU).resolve_left inhabited.ne_empty).countable.union
          (countable_iUnion fun n => (((example_2_1_3 _).mp (opened n)).resolve_left
            (dense n).nonempty.ne_empty).countable)
      obtain ⟨x, outside⟩ := (ne_univ_iff_exists_notMem (Uᶜ ∪ ⋃ n, (G n)ᶜ)).mp
        (fun full => not_countable_univ (small.mono full.ge))
      exact ⟨x, not_not.mp fun absent => outside (Or.inl absent),
        mem_iInter.mpr fun n => not_not.mp fun absent =>
          outside (Or.inr (mem_iUnion.mpr ⟨n, absent⟩))⟩
abbrev CofiniteBaireCriterion := problem_9_3_112

theorem problem_9_3_113_compact [CompactSpace X] [T2Space X] : BaireSpace X := inferInstance
abbrev CompactHausdorffBaire := @problem_9_3_113_compact

theorem problem_9_3_113_local : @LocallyCompactSpace ℕ .cofinite ∧
    @T1Space ℕ .cofinite ∧ ¬ @BaireSpace ℕ .cofinite :=
  ⟨problem_9_3_105_cofinite.1, p067_l08 _, fun baire =>
    ((problem_9_3_112 ℕ).mp baire).elim (fun finite => _root_.not_finite ℕ)
      (fun uncountable => not_countable (α := ℕ) inferInstance)⟩
abbrev LocallyCompactTOneMayFailBaire := problem_9_3_113_local

theorem problem_9_3_105_compact_kc :
    Countable (OnePoint ℚ) ∧ Infinite (OnePoint ℚ) ∧ CompactSpace (OnePoint ℚ) ∧
    CompactSetsClosed (OnePoint ℚ) ∧ ∀ p : OnePoint ℚ, ¬ IsOpen {p} := by
  haveI : NoncompactSpace ℚ := not_compactSpace_iff.mp fun compact =>
    example_9_3_1_rationals inferInstance
  refine ⟨show Countable (Option ℚ) by infer_instance, inferInstance, inferInstance,
    problem_8_1_204_b.mp problem_8_1_119, ?_⟩
  intro p opened
  obtain ⟨q, rfl⟩ := (show p ∈ range ((↑) : ℚ → OnePoint ℚ) from by
    obtain ⟨z, eq, belongs⟩ := dense_iff_inter_open.mp OnePoint.denseRange_coe
      _ opened (singleton_nonempty p)
    exact (show z = p from eq) ▸ belongs)
  apply not_isOpen_singleton q
  simpa [Set.preimage, OnePoint.coe_injective.eq_iff] using
    opened.preimage (OnePoint.continuous_coe (X := ℚ))
abbrev CompactCountableKCWithoutIsolatedPoints := problem_9_3_105_compact_kc

theorem problem_9_3_113_kc :
    CompactSpace (OnePoint ℚ) ∧ CompactSetsClosed (OnePoint ℚ) ∧ ¬ BaireSpace (OnePoint ℚ) :=
  ⟨inferInstance, problem_9_3_105_compact_kc.2.2.2.1, fun baire =>
    example_9_3_1_rationals OnePoint.isOpenEmbedding_coe.baireSpace⟩
abbrev CompactKCMayFailBaire := problem_9_3_113_kc

private abbrev usualRationals := (inferInstance : TopologicalSpace ℚ)

private theorem rationalNotIsolated (q : ℚ) : ¬ IsOpen {q} := not_isOpen_singleton q

theorem problem_9_3_121_hausdorff (t : TopologicalSpace ℚ)
    (coarser : usualRationals ≤ t) (separated : @T2Space ℚ t) :
    ¬ @LocallyCompactSpace ℚ t := by
  intro localCompact
  have never (q : ℚ) : ¬ IsOpen[t] {q} := fun opened => rationalNotIsolated q (coarser _ opened)
  letI : TopologicalSpace ℚ := t
  exact problem_9_3_111_general (X := ℚ)
    never inferInstance
abbrev RationalsNoCoarserLocallyCompactHausdorff := problem_9_3_121_hausdorff

theorem problem_9_3_207_embedding {M : Type*} [MetricSpace M] [Countable M] :
    ∃ f : M → ℝ, IsEmbedding f := by
  obtain ⟨f, embedded⟩ := Chapter06.problem_6_6_205 M
  exact ⟨_, Rat.isEmbedding_coe_real.comp embedded⟩
abbrev CountableMetricLineRepresentation := @problem_9_3_207_embedding

end Wilansky.TopologyForAnalysis.Chapter09
