import Wilansky.TopologyForAnalysis.Appendix.VectorCategory
import Wilansky.TopologyForAnalysis.Chapter12.VectorConstructions
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter09 Chapter12

-- A locally convex space is bornological if every seminorm bounded on
-- bounded sets is continuous. Here even the boundedness test is redundant.
def BornologicalVectorSpace (E : Type*) [AddCommGroup E] [Module ℝ E] [t : TopologicalSpace E] :=
  VectorTopology t ∧ LocallyConvexSpace ℝ E ∧
    ∀ p : Seminorm ℝ E, (∀ S : Set E, VectorBounded S → BddAbove (p '' S)) → Continuous p

-- The stages have the subspace topology. The last condition is the
-- universal property of the locally convex inductive limit.
def StrictLF (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :=
  T2Space E ∧ LocallyConvexSpace ℝ E ∧ ∃ stage : ℕ → Submodule ℝ E,
    StrictMono stage ∧ (∀ x : E, ∃ n, x ∈ stage n) ∧
    (∀ n, IsClosed (stage n : Set E) ∧ MetrizableSpace (stage n) ∧
      @CompleteSpace (stage n) (IsTopologicalAddGroup.rightUniformSpace (stage n))) ∧
    ∀ (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
      (f : E →ₗ[ℝ] F), Continuous f ↔ ∀ n, Continuous (f.comp (stage n).subtype)

namespace FiniteSequences

abbrev Space := ℕ →₀ ℝ
def tests : SeminormFamily ℝ Space (Seminorm ℝ Space) := id
scoped instance : TopologicalSpace Space := tests.moduleFilterBasis.topology
private theorem generated : WithSeminorms tests := ⟨rfl⟩
scoped instance : IsTopologicalAddGroup Space := generated.topologicalAddGroup
scoped instance : ContinuousSMul ℝ Space := generated.continuousSMul
scoped instance : LocallyConvexSpace ℝ Space := generated.toLocallyConvexSpace

private theorem linear {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (f : Space →ₗ[ℝ] F) : Continuous f :=
  (PolynormableSpace.withSeminorms ℝ F).continuous_of_continuous_comp f
    fun p => generated.continuous_seminorm (p.val.comp f)

private theorem hausdorff : T2Space Space := by
  haveI : T1Space Space := generated.T1_of_separating (by
    intro x nonzero
    by_contra! vanishes
    apply nonzero
    apply Finsupp.ext
    intro i
    have zero := vanishes ((normSeminorm ℝ ℝ).comp (Finsupp.lapply i : Space →ₗ[ℝ] ℝ))
    exact norm_eq_zero.mp (show ‖x i‖ = 0 from zero))
  infer_instance

private theorem notPseudo : ¬ PseudoMetrizableSpace Space := by
  intro pseudo
  obtain ⟨U,base⟩ := (𝓝 (0 : Space)).exists_antitone_basis
  -- A putative base chooses one small nonzero multiple on each axis.
  -- A single linear functional then sends all these choices to one.
  have pick (n : ℕ) : ∃ a : ℝ, a ≠ 0 ∧ a • Finsupp.single n (1 : ℝ) ∈ U n := by
    have cont : Continuous (fun a : ℝ => a • Finsupp.single n (1 : ℝ)) :=
      continuous_id.smul continuous_const
    have near : {a : ℝ | a • Finsupp.single n (1 : ℝ) ∈ U n} ∈ 𝓝 0 :=
      cont.continuousAt.preimage_mem_nhds (by simpa using base.mem n)
    obtain ⟨a,positive,hit⟩ := Filter.nonempty_of_mem
      (inter_mem (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) (nhdsWithin_le_nhds near))
    exact ⟨a,(mem_Ioi.mp positive).ne',hit⟩
  choose a nonzero inside using pick
  let f := Finsupp.linearCombination ℝ (fun n => (a n)⁻¹)
  have small : f ⁻¹' {1}ᶜ ∈ 𝓝 (0 : Space) :=
    (isOpen_compl_singleton.preimage (linear f)).mem_nhds (by simp)
  obtain ⟨n,sub⟩ := base.mem_iff.mp small
  have missed := sub (inside n)
  change f (a n • Finsupp.single n 1) ≠ 1 at missed
  exact missed (by simp [f,map_smul,Finsupp.linearCombination_single,nonzero n])

private def stage (n : ℕ) : Submodule ℝ Space := Finsupp.supported ℝ ℝ (Iic n)

private theorem finiteStage (n : ℕ) : FiniteDimensional ℝ (stage n) := by
  unfold stage
  rw [Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite ℝ ((finite_Iic n).image _)

private theorem limitSpace : StrictLF Space := by
  haveI := hausdorff
  refine ⟨hausdorff,inferInstance,stage,?_,?_,?_,?_⟩
  · intro n m lt
    refine lt_of_le_not_ge (Finsupp.supported_mono (Iic_subset_Iic.mpr lt.le)) ?_
    intro wrong
    have hit : Finsupp.single m (1 : ℝ) ∈ stage n :=
      wrong (Finsupp.single_mem_supported ℝ (1 : ℝ) (mem_Iic.mpr le_rfl))
    have zero := (Finsupp.mem_supported' ℝ _).mp hit m (not_le.mpr lt)
    simp at zero
  · intro x
    refine ⟨x.support.sup id, (Finsupp.mem_supported ℝ x).mpr ?_⟩
    exact fun i hit => Finset.le_sup (f := id) (show i ∈ x.support from hit)
  · intro n
    haveI := finiteStage n
    haveI : Module.Free ℝ (stage n) := Module.Free.of_divisionRing ℝ (stage n)
    let chart := (Module.finBasis ℝ (stage n)).equivFunL
    refine ⟨(stage n).closed_of_finiteDimensional,
      chart.toHomeomorph.isEmbedding.metrizableSpace,?_⟩
    letI := IsTopologicalAddGroup.rightUniformSpace (stage n)
    haveI : IsUniformAddGroup (stage n) := isUniformAddGroup_of_addCommGroup
    exact FiniteDimensional.complete ℝ (stage n)
  · intro F _ _ _ _ _ _ f
    exact ⟨fun cont _ => cont.comp continuous_subtype_val,fun _ => linear f⟩

end FiniteSequences

open FiniteSequences

theorem p378_l63 : VectorTopology (E := Space) inferInstance ∧ T2Space Space ∧
    LocallyConvexSpace ℝ Space ∧ Nonempty (Module.Basis ℕ ℝ Space) ∧
    ¬ PseudoMetrizableSpace Space :=
  ⟨⟨inferInstance,inferInstance⟩,hausdorff,inferInstance,⟨Finsupp.basisSingleOne⟩,notPseudo⟩
abbrev CountableDimensionalLocallyConvexNotPseudometrizable := p378_l63

theorem p378_l51 : BornologicalVectorSpace Space ∧ T2Space Space ∧
    ¬ PseudoMetrizableSpace Space :=
  ⟨⟨p378_l63.1,inferInstance,fun p _ => generated.continuous_seminorm p⟩,hausdorff,notPseudo⟩
abbrev BornologicalWithoutPseudometrization := p378_l51

theorem p353_l92 : StrictLF Space ∧ ¬ BaireSpace Space := by
  haveI := hausdorff
  exact ⟨limitSpace,fun baire => p354_l48 (E := Space) Finsupp.basisSingleOne theorem_9_3_4⟩
abbrev StrictInductiveLimitNeedNotBeBaire := p353_l92

theorem p369_l92 : StrictLF Space ∧ ¬ MetrizableSpace Space :=
  ⟨limitSpace,fun metric => notPseudo inferInstance⟩
abbrev StrictInductiveLimitNeedNotBeMetrizable := p369_l92

end Wilansky.TopologyForAnalysis.Appendix
