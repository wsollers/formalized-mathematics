import Wilansky.TopologyForAnalysis.Chapter08.InfinityLimits
import Wilansky.TopologyForAnalysis.Chapter08.LocalProperties
import Wilansky.TopologyForAnalysis.Chapter05.SmallSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter02 Chapter03 Chapter05
variable {X : Type*} [TopologicalSpace X]

theorem problem_8_1_127_rationals :
    PreconnectedSpace (OnePoint RationalCopy) ∧ TotallyDisconnectedSpace RationalCopy := by
  haveI : Countable RationalCopy := (countable_range _).to_subtype
  refine ⟨(problem_8_1_127_corrected example_5_4_4_a).mpr ?_,
    problem_5_2_111_a problem_5_3_102⟩
  intro U opened compact
  let inclusion := (Subtype.val : RationalCopy → ℝ)
  have dense : DenseRange inclusion := denseRange_subtype_val.mpr Rat.denseRange_cast
  have inducing : IsDenseInducing inclusion := ⟨IsEmbedding.subtypeVal.isInducing,dense⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x member
  have around := inducing.closure_image_mem_nhds (opened.mem_nhds member)
  rw [(compact.image continuous_subtype_val).isClosed.closure_eq] at around
  obtain ⟨y,⟨q,_,rfl⟩,irrational⟩ := mem_closure_iff_nhds.mp (dense_irrational (inclusion x))
    _ around
  exact irrational q.property
abbrev InfinityDispersesRationalExtension := problem_8_1_127_rationals

theorem problem_8_1_130_hint (hemi : Hemicompact X) {D : Set X}
    (escapes : ¬ IsCompact (closure D)) :
    ∃ u : ℕ → D, Tendsto (fun n => (↑(u n).val : OnePoint X)) atTop (𝓝 ∞) := by
  let includeD := fun x : D => (↑x.val : OnePoint X)
  have adherent : ∞ ∈ closure (range includeD) := by
    apply mem_closure_iff_nhds.mpr
    intro N near
    obtain ⟨K,⟨closed,compact⟩,inside⟩ := hasBasis_nhds_infty.mem_iff.mp near
    obtain ⟨x,hit,missing⟩ := not_subset.mp (show ¬ D ⊆ K from fun smaller =>
      escapes (compact.of_isClosed_subset isClosed_closure (closure_minimal smaller closed)))
    exact ⟨↑x,inside (.inl (mem_image_of_mem _ missing)),⟨⟨x,hit⟩,rfl⟩⟩
  obtain ⟨v,inside,limit⟩ := (theorem_3_1_1 (problem_8_1_113_a.mp hemi)).mp adherent
  choose u agrees using inside
  exact ⟨u,limit.congr' (.of_forall fun n => (agrees n).symm)⟩
abbrev EscapeInAmbientOnePointSpace := @problem_8_1_130_hint

-- `[R1Space X]` added because of Errata Wilansky-040.
theorem problem_8_1_130_corrected [R1Space X] (hemi : Hemicompact X) {D : Set X}
    (escapes : ¬ IsCompact (closure D)) :
    ∃ u : ℕ → D, Tendsto (fun n => (↑(u n) : OnePoint D)) atTop (𝓝 ∞) := by
  obtain ⟨u,limit⟩ := problem_8_1_130_hint hemi escapes
  refine ⟨u,tendsto_def.mpr fun N near => ?_⟩
  obtain ⟨K,⟨_,compact⟩,inside⟩ := hasBasis_nhds_infty.mem_iff.mp near
  have ambient := (compact.image continuous_subtype_val).closure
  have away := limit.eventually
    ((isOpen_compl_image_coe.mpr ⟨isClosed_closure,ambient⟩).mem_nhds infty_notMem_image_coe)
  exact away.mono fun n missing => inside (.inl (mem_image_of_mem _
    (show u n ∉ K from fun hit => missing (mem_image_of_mem _
      (subset_closure (mem_image_of_mem _ hit))))))
abbrev EscapeInSubspaceOnePointSpace := @problem_8_1_130_corrected

theorem problem_8_1_201 [Uncountable X] [DiscreteTopology X] :
    T2Space (OnePoint X) ∧ ¬ ∃ B : Set (Set (OnePoint X)), LocalBase ∞ B ∧
      ∀ U ∈ B, ∀ V ∈ B, U ⊆ V ∨ V ⊆ U := by
  refine ⟨inferInstance,?_⟩
  rintro ⟨B,basis,chain⟩
  let sequence := Infinite.natEmbedding X
  choose U member avoids using fun n => basis.2 _
    (isOpen_compl_singleton.mem_nhds (show (∞ : OnePoint X) ≠ ↑(sequence n)
      from (coe_ne_infty _).symm))
  apply (problem_8_1_132 (X := X)).2
  refine (p047_l27 (∞ : OnePoint X)).mpr ⟨range U,countable_range _,?_,?_⟩
  · rintro _ ⟨n,rfl⟩; exact basis.1 _ (member n)
  · intro N near
    obtain ⟨V,belongs,inside⟩ := basis.2 _ near
    obtain ⟨K,⟨_,compact⟩,bound⟩ := hasBasis_nhds_infty.mem_iff.mp (basis.1 _ belongs)
    obtain ⟨_,⟨n,rfl⟩,outside⟩ := not_subset.mp (show ¬ range sequence ⊆ K from
      fun smaller => (infinite_range_of_injective sequence.injective)
        (compact.finite_of_discrete.subset smaller))
    have hit := bound (.inl (mem_image_of_mem _ outside))
    exact ⟨_,mem_range_self n,((chain _ (member n) _ belongs).resolve_right
      (fun larger => avoids n (larger hit) rfl)).trans inside⟩
abbrev HausdorffInfinityWithoutNestedBase := @problem_8_1_201

end Wilansky.TopologyForAnalysis.Chapter08
