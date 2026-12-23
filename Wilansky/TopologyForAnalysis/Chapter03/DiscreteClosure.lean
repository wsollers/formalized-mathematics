import Wilansky.TopologyForAnalysis.Chapter01.Cardinalities
import Wilansky.TopologyForAnalysis.Chapter03.Subspaces
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.CantorSet

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter01

-- Even positions carry data; a single odd marker records the end of a finite prefix.
def marked (bits : BinarySequences) (n j : ℕ) : Bool :=
  if j = 2*n+1 then true else
    if j % 2 = 0 ∧ j < 2*n then bits (Equiv.pnatEquivNat.symm (j/2)) else false

def stream (bits : BinarySequences) (j : ℕ) : Bool :=
  if j % 2 = 0 then bits (Equiv.pnatEquivNat.symm (j/2)) else false

def samples := {s : ℕ → Bool | ∃ bits n, s = marked bits n}

theorem samplesDiscrete : IsDiscrete samples := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  rintro _ ⟨bits,n,rfl⟩
  let cylinder := ⋂ j ∈ Iic (2*n+1), {s : ℕ → Bool | s j = marked bits n j}
  have opened : IsOpen cylinder := (finite_Iic _).isOpen_biInter
    fun j _ => (isOpen_discrete {marked bits n j}).preimage
      (continuous_apply (A := fun _ : ℕ => Bool) j)
  refine ⟨cylinder,opened,Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨mem_iInter₂.mpr fun _ _ => rfl,bits,n,rfl⟩)⟩
  rintro _ ⟨inside,other,m,rfl⟩
  have agree (j : ℕ) (bound : j ≤ 2*n+1) : marked other m j = marked bits n j :=
    mem_iInter₂.mp inside j bound
  have same : m = n := by
    have marker := agree (2*n+1) le_rfl
    by_contra different
    simp [marked,show 2*n+1 ≠ 2*m+1 by omega,show (2*n+1)%2 ≠ 0 by omega] at marker
  subst m
  apply mem_singleton_iff.2
  funext j
  by_cases bound : j ≤ 2*n+1
  · exact agree j bound
  · simp [marked,show j ≠ 2*n+1 by omega,show ¬ j < 2*n by omega]

theorem streamLimit (bits : BinarySequences) : Tendsto (marked bits) atTop (𝓝 (stream bits)) := by
  apply tendsto_pi_nhds.2
  intro j
  apply problem_3_1_1
  filter_upwards [eventually_gt_atTop j] with n late
  simp [marked,stream,show j ≠ 2*n+1 by omega,show j < 2*n by omega]

theorem problem_3_2_202 : ∃ S : Set ℝ, DiscreteTopology S ∧ ¬ (closure S).Countable := by
  let embedding := (Subtype.val : cantorSet → ℝ) ∘ cantorSetHomeomorphNatToBool.symm
  have inducing : IsInducing embedding :=
    IsInducing.subtypeVal.comp cantorSetHomeomorphNatToBool.symm.isInducing
  refine ⟨embedding '' samples,isDiscrete_iff_discreteTopology.mp (samplesDiscrete.image inducing),?_⟩
  intro small
  letI : Countable (closure (embedding '' samples)) := countable_coe_iff.2 small
  have adherent (bits : BinarySequences) : embedding (stream bits) ∈ closure (embedding '' samples) :=
    problem_3_1_3 (u := embedding ∘ marked bits) (fun n => ⟨_,⟨bits,n,rfl⟩,rfl⟩)
      (inducing.continuous.continuousAt.tendsto.comp (streamLimit bits))
  let encode := fun bits => (⟨_,adherent bits⟩ : closure (embedding '' samples))
  have injective : Function.Injective encode := by
    intro a b equal
    have samePoint : embedding (stream a) = embedding (stream b) :=
      congrArg (fun z : closure (embedding '' samples) => z.val) equal
    have same : stream a = stream b := cantorSetHomeomorphNatToBool.symm.injective
      (Subtype.ext samePoint)
    funext j
    simpa [stream] using congrFun same (2 * Equiv.pnatEquivNat j)
  letI := problem_1_2_201_sequences
  exact not_countable_univ (α := BinarySequences) (countable_univ_iff.2 injective.countable)
abbrev DiscreteRealSetWithUncountableClosure := problem_3_2_202

end Wilansky.TopologyForAnalysis.Chapter03
