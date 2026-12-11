import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Constructions
import Mathlib.Order.Filter.CountablyGenerated

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix3
open Set Filter Topology TopologicalSpace
universe u v

theorem productMetrizableCriterion {ι : Type u} (X : ι → Type v)
    [∀ i, TopologicalSpace (X i)] [∀ i, Nontrivial (X i)] :
    MetrizableSpace (∀ i, X i) ↔ (∀ i, MetrizableSpace (X i)) ∧ Countable ι := by
  classical
  constructor
  · intro h
    letI := h
    let x : ∀ i, X i := fun _ => Classical.arbitrary _
    have hfac (i : ι) : MetrizableSpace (X i) := by
      have hi : Function.LeftInverse (fun z : ∀ j, X j => z i)
          (fun y : X i => Function.update x i y) := by intro y; simp
      apply (hi.isEmbedding (continuous_apply i) ?_).metrizableSpace
      exact (continuous_update i).comp (continuous_const.prodMk continuous_id)
    letI : ∀ i, MetrizableSpace (X i) := hfac
    choose y hy using fun i => exists_ne (x i)
    obtain ⟨U,hU⟩ := (𝓝 x).exists_antitone_basis
    have hF (n : ℕ) : ∃ F : Finset ι, F.piecewise x y ∈ U n :=
      exists_finset_piecewise_mem_of_mem_nhds (hU.toHasBasis.mem_of_mem trivial) y
    choose F hF using hF
    have hcover : (univ : Set ι) ⊆ ⋃ n, (F n : Set ι) := by
      intro i _
      by_contra hi
      have hin : ∀ n, i ∉ F n := by simpa using hi
      have hn : {z : ∀ j, X j | z i ≠ y i} ∈ 𝓝 x :=
        (isClosed_singleton.isOpen_compl.preimage (continuous_apply i)).mem_nhds (hy i).symm
      obtain ⟨n,_,hn⟩ := hU.toHasBasis.mem_iff.mp hn
      have hbad := hn (hF n)
      exact hbad (Finset.piecewise_eq_of_notMem _ _ _ (hin n))
    exact ⟨hfac, Set.countable_univ_iff.mp
      ((Set.countable_iUnion fun n => (F n).countable_toSet).mono hcover)⟩
  · rintro ⟨hf,hc⟩
    letI := hc
    letI := hf
    letI : ∀ i, UniformSpace (X i) := fun i => pseudoMetrizableSpaceUniformity (X i)
    letI : ∀ i, (uniformity (X i)).IsCountablyGenerated :=
      fun i => pseudoMetrizableSpaceUniformity_countably_generated (X i)
    letI : PseudoMetrizableSpace (∀ i, X i) := inferInstance
    exact {}
abbrev ProductMetrizableCriterion := @productMetrizableCriterion
end Kaplansky.SetTheoryAndMetricSpaces.Appendix3
