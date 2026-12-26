import Wilansky.TopologyForAnalysis.Chapter08.RealPowers
import Wilansky.TopologyForAnalysis.Chapter07.ThinCubes

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Filter Topology TopologicalSpace Cardinal Chapter02 Chapter05 Chapter06 Chapter07
open scoped Cardinal

private abbrev WideCube := Set ℝ → Bool
private def summit : WideCube := fun _ => true
private def sparse : Set WideCube := {f | {i | f i ≠ false}.Countable}
private def peaked : Set WideCube := insert summit sparse
private def peak : peaked := ⟨summit,mem_insert _ _⟩

private theorem peakedDense : Dense peaked := by
  classical
  intro point
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨support,finite,forces⟩ := p119_l36 near
  let mask : WideCube := fun i => if i ∈ support then point i else false
  refine ⟨mask,forces mask (fun _ member => if_pos member),Or.inr ?_⟩
  exact finite.countable.mono fun i changed =>
    Classical.byContradiction fun outside => changed (if_neg outside)

private theorem sparseSequential : IsSeqCompact sparse := by
  classical
  intro terms inside
  let active := ⋃ n, {i | terms n i ≠ false}
  have small : active.Countable := countable_iUnion fun n => inside n
  letI : Countable active := small
  haveI : SeqCompactSpace (active → Bool) := theorem_7_4_2
  obtain ⟨limit,indices,increasing,converges⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n (i : active) => terms n i.val)
  let extend : WideCube := fun i => if member : i ∈ active then limit ⟨i,member⟩ else false
  refine ⟨extend,small.mono (fun i changed => Classical.byContradiction fun outside =>
    changed (dif_neg outside)),indices,increasing,tendsto_pi_nhds.mpr ?_⟩
  intro i
  by_cases member : i ∈ active
  · rw [show extend i = _ from dif_pos member]
    exact tendsto_pi_nhds.mp converges ⟨i,member⟩
  · rw [show extend i = false from dif_neg member]
    exact tendsto_const_nhds.congr' (.of_forall fun n => Eq.symm
      (Classical.byContradiction fun changed =>
        member (mem_iUnion.mpr ⟨indices n,changed⟩)))

private theorem peakWeight : PointWeight peak ≤ 𝔠 := by
  let slice (x : ℝ) := {p : peaked | p.val {x} = true}
  have opened : ∀ U ∈ range slice, IsOpen U := by
    rintro _ ⟨x,rfl⟩
    exact (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : Set ℝ => Bool) {x}).comp continuous_subtype_val)
  have cut : ⋂₀ range slice = {peak} := by
    ext p
    constructor
    · intro member
      rcases p.property with same | few
      · exact Subtype.ext same
      have small := (show {i | p.val i ≠ false}.Countable from few).preimage
        (show Function.Injective (fun x : ℝ => ({x} : Set ℝ)) from singleton_injective)
      exfalso
      apply not_countable_univ (α := ℝ)
      refine small.mono fun x _ => ?_
      have active : p.val {x} = true := mem_sInter.mp member _ (mem_range_self x)
      exact (show p.val {x} ≠ false by rw [active]; decide)
    · rintro rfl
      exact mem_sInter.mpr (by rintro _ ⟨x,rfl⟩; rfl)
  have bound : PointWeight peak ≤ #(range slice) :=
    csInf_le (OrderBot.bddBelow _) ⟨range slice,opened,cut,rfl⟩
  exact bound.trans (mk_range_le.trans_eq mk_real)

private theorem largeCharacter : 𝔠 < PointCharacter summit := by
  classical
  let sizes := {n : Cardinal.{0} | ∃ B : Set (Set WideCube), LocalBase summit B ∧ #B = n}
  have inhabited : sizes.Nonempty :=
    ⟨_,(𝓝 summit).sets,⟨fun _ near => near,fun V near => ⟨V,near,Subset.rfl⟩⟩,rfl⟩
  obtain ⟨B,basis,size⟩ := (show sInf sizes ∈ sizes from csInf_mem inhabited)
  change 𝔠 < sInf sizes
  rw [← size]
  by_contra! bound
  choose support finite forces using fun U : B => p119_l36 (basis.1 _ U.property)
  have covers : (⋃ U, support U) = Set.univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨V,member,inside⟩ := basis.2 _
      (((isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (A := fun _ : Set ℝ => Bool) i)).mem_nhds (x := summit)
        (show summit i = true from rfl))
    let U : B := ⟨V,member⟩
    refine mem_iUnion.mpr ⟨U,?_⟩
    by_contra absent
    let flip : WideCube := fun j => if j = i then false else true
    have agrees (j) (member : j ∈ support U) : flip j = summit j := by
      have different : j ≠ i := fun equal => absent (equal ▸ member)
      exact if_neg different
    have hit : flip i = true := inside (forces U flip agrees)
    simp [flip] at hit
  have estimate := (mk_iUnion_le support).trans (show #B * (⨆ U, #(support U)) ≤ 𝔠 from by
    calc
      _ ≤ 𝔠 * ℵ₀ := by
        have few : (⨆ U, #(support U)) ≤ ℵ₀ :=
          ciSup_le' fun U => le_aleph0_iff_set_countable.mpr (finite U).countable
        gcongr
      _ = 𝔠 := mul_aleph0_eq aleph0_le_continuum)
  rw [covers,mk_univ,mk_set,mk_real] at estimate
  exact (Cardinal.cantor 𝔠).not_ge estimate

theorem problem_8_6_201_weight :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T35Space X) (x : X),
      PointWeight x < PointWeight (upsilonMap x) := by
  have compact : IsCountablyCompact peaked := by
    rw [peaked,← singleton_union]
    exact isCountablyCompact_singleton.union sparseSequential.isCountablyCompact
  haveI : CountablyCompactSpace peaked := isCountablyCompact_iff_countablyCompactSpace.mp compact
  have full : Upsilon (↥peaked) = Set.univ := problem_8_6_1.mpr problem_7_1_114
  haveI : CompactSpace (↥(Upsilon (↥peaked))) :=
    isCompact_iff_compactSpace.mp (by rw [full]; exact isCompact_univ)
  let bottom : peaked := ⟨fun _ => false,Or.inr (by simp [sparse])⟩
  haveI : Nontrivial (↥(Upsilon (↥peaked))) :=
    ⟨⟨upsilonMap peak,upsilonMap bottom,fun same => (show true ≠ false by decide)
      (congrArg (fun p : peaked => p.val ∅) (upsilonEmbedding.injective same))⟩⟩
  have dense : DenseRange (Subtype.val : peaked → WideCube) := by
    rw [DenseRange,Subtype.range_coe]; exact peakedDense
  refine ⟨↥peaked,inferInstance,inferInstance,peak,?_⟩
  rw [← problem_5_4_208_b_corrected (upsilonMap peak) univ_mem isCompact_univ,
    ← problem_8_6_201_character,denseCharacter IsEmbedding.subtypeVal dense peak]
  exact peakWeight.trans_lt largeCharacter
abbrev RealcompactificationCanIncreasePointWeight := problem_8_6_201_weight

end Wilansky.TopologyForAnalysis.Chapter08
