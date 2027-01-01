import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Mathlib.Order.Filter.AtTopBot.Finite

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Filter Set Topology Chapter03
variable {X : Type*} [TopologicalSpace X]

theorem p142_l57 : letI := DensityTopology
    NetCluster Nat.succ 0 ∧ ¬ ∃ (point : ℕ) (indices : ℕ → ℕ),
      StrictMono indices ∧ Tendsto (Nat.succ ∘ indices) atTop (𝓝 point) := by
  letI := DensityTopology
  refine ⟨(lemma_7_1_1 _).2 ?_, ?_⟩
  · intro U near
    apply frequently_atTop.2
    intro start
    have cut : IsOpen (Ioc 0 start)ᶜ := fun _ => densityOfFiniteComplement (by simp)
    obtain ⟨n, ⟨⟨inside, late⟩, _⟩, different⟩ :=
      accPt_iff_nhds.1 ((problem_3_1_108_b 0).2 rfl) _
        (inter_mem near (cut.mem_nhds (by simp)))
    simp only [mem_compl_iff, mem_Ioc] at late
    exact ⟨n-1, by omega, by rwa [show (n-1).succ = n by omega]⟩
  · rintro ⟨point, indices, increasing, limit⟩
    by_cases zero : point = 0
    · subst point
      exact problem_3_1_201_a (fun _ => Nat.succ_pos _) limit
    have isolated : IsOpen ({point} : Set ℕ) := fun same => (zero (Eq.symm same)).elim
    obtain ⟨start, constant⟩ := eventually_atTop.1 (limit.eventually
      (eventually_mem_set.mpr (isolated.mem_nhds (mem_singleton point))))
    have same : (indices start).succ = (indices (start + 1)).succ :=
      (show (indices start).succ = point from constant _ le_rfl).trans
        (Eq.symm (constant _ (Nat.le_succ start)))
    exact (increasing (Nat.lt_succ_self start)).ne (Nat.succ.inj same)
abbrev DensityClusterWithoutSubsequence := p142_l57

omit [TopologicalSpace X] in
theorem p143_l20 {terms : ℕ → X} (finite : (range terms).Finite) :
    ∃ x ∈ range terms, ∃ᶠ n in atTop, terms n = x := by
  by_contra! misses
  have eventuallyAvoids : ∀ᶠ n in atTop, ∀ x ∈ range terms, terms n ≠ x :=
    (eventually_all_finite finite).2 misses
  obtain ⟨n, avoids⟩ := eventuallyAvoids.exists
  exact avoids _ (mem_range_self n) rfl
abbrev FiniteRangeRepeatsOften := @p143_l20

theorem problem_7_1_12_hint {terms : ℕ → X} (finite : (range terms).Finite) :
    ∃ x ∈ range terms, ∃ indices : ℕ → ℕ, StrictMono indices ∧
      Tendsto (terms ∘ indices) atTop (𝓝 x) := by
  obtain ⟨point, member, often⟩ := p143_l20 finite
  obtain ⟨indices, increasing, same⟩ := extraction_of_frequently_atTop often
  exact ⟨point, member, indices, increasing,
    tendsto_const_nhds.congr' (.of_forall fun k => (same k).symm)⟩
abbrev FiniteRangeAdmitsConvergentSubsequence := @problem_7_1_12_hint

theorem problem_7_1_12_counterexample :
    (∀ S : Set ℕ, S.Infinite → ∃ sequence : ℕ → ℕ, (∀ n, sequence n ∈ S) ∧
      ∃ x, Tendsto sequence atTop (𝓝 x)) ∧ ¬ SeqCompactSpace ℕ := by
  refine ⟨fun S infinite => ?_, fun sequential => Chapter05.problem_5_4_13
    (problem_7_1_4 (X := ℕ))⟩
  obtain ⟨point, member⟩ := infinite.nonempty
  exact ⟨fun _ => point, fun _ => member, point, tendsto_const_nhds⟩
abbrev ConstantSequencesDoNotSuffice := problem_7_1_12_counterexample

-- Distinct terms and a limit in `S` required because of Errata Wilansky-031.
theorem problem_7_1_12_corrected {S : Set X} : IsSeqCompact S ↔
    ∀ A ⊆ S, A.Infinite → ∃ sequence : ℕ → X, Function.Injective sequence ∧
      (∀ n, sequence n ∈ A) ∧ ∃ x ∈ S, Tendsto sequence atTop (𝓝 x) := by
  constructor
  · intro compact A inside infinite
    let enumeration := Set.Infinite.natEmbedding A infinite
    let sample : ℕ → X := Subtype.val ∘ enumeration
    have distinct : Function.Injective sample :=
      Subtype.val_injective.comp enumeration.injective
    obtain ⟨point, member, indices, increasing, limit⟩ :=
      compact (x := sample) (fun n => inside (enumeration n).property)
    exact ⟨_, distinct.comp increasing.injective, fun n => (enumeration (indices n)).property,
      point, member, limit⟩
  intro selection terms inside
  rcases (range terms).finite_or_infinite with finite | infinite
  · obtain ⟨point, ⟨n, rfl⟩, selection⟩ := problem_7_1_12_hint finite
    exact ⟨_, inside n, selection⟩
  obtain ⟨selected, distinct, occurs, point, member, limit⟩ :=
    selection _ (range_subset_iff.2 inside) infinite
  choose index termAtIndex using occurs
  have injective : Function.Injective index := fun i j same =>
    distinct ((termAtIndex i).symm.trans ((congrArg terms same).trans (termAtIndex j)))
  have escapes : Tendsto index atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using injective.tendsto_cofinite
  obtain ⟨indices, increasing, originalOrder⟩ := strictMono_subseq_of_tendsto_atTop escapes
  exact ⟨point, member, _, originalOrder, (limit.comp increasing.tendsto_atTop).congr'
    (.of_forall fun n => (termAtIndex (indices n)).symm)⟩
abbrev DistinctSequencesCharacterizeSequentialCompactness := @problem_7_1_12_corrected

end Wilansky.TopologyForAnalysis.Chapter07
