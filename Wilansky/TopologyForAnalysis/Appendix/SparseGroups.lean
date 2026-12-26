import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Wilansky.TopologyForAnalysis.Chapter07.ThinCubes
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter06 Chapter07

theorem p354_l98 : CompleteSpace (ℝ → ℝ) ∧ IsTopologicalAddGroup (ℝ → ℝ) ∧
    ContinuousSMul ℝ (ℝ → ℝ) ∧ ∃ S : Set (ℝ → ℝ), IsCountablyCompact S ∧ ¬ IsCompact S := by
  let realBit : Bool → ℝ := fun bit => if bit then 1 else 0
  have faithful : Function.Injective realBit := by
    intro x y
    cases x <;> cases y <;> simp [realBit]
  let send : BinaryCube → ℝ → ℝ := fun f i => realBit (f i)
  have embedding : IsEmbedding send := IsEmbedding.piMap fun _ =>
    ((show Continuous realBit from continuous_of_discreteTopology).isClosedEmbedding
      faithful).isEmbedding
  obtain ⟨_,_,small,_,failure⟩ := p154_l09
  exact ⟨inferInstance,inferInstance,inferInstance,send '' thin false,
    small.image embedding.continuous,fun compact => failure (embedding.isCompact_iff.mpr compact)⟩
abbrev CountablyCompactNoncompactTraceInCompleteRealPower := p354_l98

abbrev RowCube := ℕ × ℝ → ZMod 2

def sparseGroup : AddSubgroup RowCube where
  carrier := {f | {i | f i ≠ 0}.Countable}
  zero_mem' := by simp
  add_mem' := by
    intro f g smallF smallG
    change {i | f i ≠ 0}.Countable at smallF
    change {i | g i ≠ 0}.Countable at smallG
    apply (smallF.union smallG).mono
    intro i changed
    by_contra absent
    simp only [mem_union,mem_setOf_eq,not_or,not_not] at absent
    exact changed (by simp [absent.1,absent.2])
  neg_mem' := by
    intro f small
    change {i | f i ≠ 0}.Countable at small
    change {i | (-f) i ≠ 0}.Countable
    simpa only [Pi.neg_apply,ne_eq,neg_eq_zero] using small

def boundedRows : AddSubgroup RowCube where
  carrier := {f | ∃ cutoff : ℕ, ∀ n ≥ cutoff, {r | f (n,r) ≠ 0}.Countable}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a,first⟩ ⟨b,second⟩
    refine ⟨max a b,fun n late => ?_⟩
    apply ((first n ((le_max_left _ _).trans late)).union
      (second n ((le_max_right _ _).trans late))).mono
    intro r changed
    by_contra absent
    simp only [mem_union,mem_setOf_eq,not_or,not_not] at absent
    exact changed (by simp [absent.1,absent.2])
  neg_mem' := by
    rintro f ⟨cutoff,small⟩
    refine ⟨cutoff,fun n late => ?_⟩
    simpa only [Pi.neg_apply,ne_eq,neg_eq_zero] using small n late

private theorem sparseIncluded : sparseGroup ≤ boundedRows := by
  intro f small
  change {i | f i ≠ 0}.Countable at small
  refine ⟨0,fun n _ => ?_⟩
  apply (small.image Prod.snd).mono
  exact fun r hit => ⟨(n,r),hit,rfl⟩

private theorem sparseDense : Dense (sparseGroup : Set RowCube) := by
  classical
  intro point
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨indices,few,controls⟩ := p119_l36 near
  let mask : RowCube := fun i => if i ∈ indices then point i else 0
  exact ⟨mask,controls mask (fun _ member => if_pos member),
    few.countable.mono fun i changed => Classical.byContradiction fun outside =>
      changed (if_neg outside)⟩

private theorem sparseSequences : IsSeqCompact (sparseGroup : Set RowCube) := by
  classical
  intro terms inside
  let used := ⋃ n, {i | terms n i ≠ 0}
  have small : used.Countable := countable_iUnion fun n => inside n
  letI : Countable used := small
  haveI : SeqCompactSpace (used → ZMod 2) := theorem_7_4_2
  obtain ⟨limit,indices,increases,converges⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n (i : used) => terms n i.val)
  let extend : RowCube := fun i => if member : i ∈ used then limit ⟨i,member⟩ else 0
  refine ⟨extend,small.mono (fun i changed => Classical.byContradiction fun outside =>
    changed (dif_neg outside)),indices,increases,tendsto_pi_nhds.mpr ?_⟩
  intro i
  by_cases member : i ∈ used
  · rw [show extend i = _ from dif_pos member]
    exact tendsto_pi_nhds.mp converges ⟨i,member⟩
  · rw [show extend i = 0 from dif_neg member]
    exact tendsto_const_nhds.congr' (.of_forall fun n => Eq.symm
      (Classical.byContradiction fun changed => member (mem_iUnion.mpr ⟨indices n,changed⟩)))

theorem p354_l100 : IsTopologicalAddGroup sparseGroup ∧ T2Space sparseGroup ∧
    CountablyCompactSpace sparseGroup ∧ ¬ CompactSpace sparseGroup := by
  refine ⟨inferInstance,inferInstance,
    isCountablyCompact_iff_countablyCompactSpace.mp sparseSequences.isCountablyCompact,
    fun compact => ?_⟩
  have closed := (isCompact_iff_compactSpace.mpr compact).isClosed
  have few : {i : ℕ × ℝ | (1 : ZMod 2) ≠ 0}.Countable :=
    show (fun _ => 1) ∈ (sparseGroup : Set RowCube) from
      closed.closure_eq ▸ sparseDense (fun _ => 1)
  exact not_countable_univ (few.mono fun _ _ => one_ne_zero)
abbrev CountableSupportGivesNoncompactCountablyCompactGroup := p354_l100

def sparseTrace : Set boundedRows := Subtype.val ⁻¹' (sparseGroup : Set RowCube)

theorem p387_l63 : IsTopologicalAddGroup boundedRows ∧ T35Space boundedRows ∧
    Dense sparseTrace ∧ IsSeqCompact sparseTrace ∧ IsCountablyCompact sparseTrace ∧
    ¬ CountablyCompactSpace boundedRows := by
  have same : Subtype.val '' sparseTrace = (sparseGroup : Set RowCube) := by
    ext f
    exact ⟨by rintro ⟨g,small,rfl⟩; exact small,fun small => ⟨⟨f,sparseIncluded small⟩,small,rfl⟩⟩
  have sequential : IsSeqCompact sparseTrace := by
    rw [Subtype.isSeqCompact_iff,same]
    exact sparseSequences
  refine ⟨inferInstance,inferInstance,?_,sequential,sequential.isCountablyCompact,?_⟩
  · intro point
    rw [closure_subtype,same]
    exact sparseDense point.val
  intro compact
  let steps : ℕ → boundedRows := fun k =>
    ⟨fun i => if i.1 < k then 1 else 0, k,fun n late => by simp [not_lt.mpr late]⟩
  obtain ⟨f,cluster⟩ := theorem_7_1_2_ii.mp compact steps
  obtain ⟨n,tail⟩ := f.property
  obtain ⟨r,zero⟩ : ∃ r, f.val (n,r) = 0 := by
    by_contra! nonzero
    exact not_countable_univ ((tail n le_rfl).mono fun r _ => nonzero r)
  have test : Continuous (fun g : boundedRows => g.val (n,r)) :=
    (continuous_apply _).comp continuous_subtype_val
  have near := (isOpen_discrete ({0} : Set (ZMod 2)) |>.preimage test).mem_nhds
    (show f ∈ (fun g : boundedRows => g.val (n,r)) ⁻¹' {0} from zero)
  obtain ⟨k,hit,late⟩ := ((mapClusterPt_iff_frequently.mp cluster _ near).and_eventually
    (eventually_gt_atTop n)).exists
  exact one_ne_zero (show (1 : ZMod 2) = 0 by simpa [steps,late] using hit)
abbrev DenseSequentiallyCompactSubspaceOfNonCountablyCompactGroup := p387_l63

theorem p359_l86 : Pseudocompact boundedRows ∧ ¬ CountablyCompactSpace boundedRows := by
  obtain ⟨_,_,dense,_,small,failure⟩ := p387_l63
  refine ⟨fun f => ?_,failure⟩
  have compact := (small.image f.continuous).isCompact
  have contains : range f ⊆ f '' sparseTrace := by
    simpa only [compact.isClosed.closure_eq,dense.closure_eq,image_univ] using
      (image_closure_subset_closure_image (s := sparseTrace) f.continuous)
  exact ⟨compact.bddAbove.mono contains,compact.bddBelow.mono contains⟩
abbrev PseudocompactGroupCanFailCountableCompactness := p359_l86

end Wilansky.TopologyForAnalysis.Appendix
