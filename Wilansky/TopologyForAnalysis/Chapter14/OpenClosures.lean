import Wilansky.TopologyForAnalysis.Chapter02.SeparationExamples
import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder
import Wilansky.TopologyForAnalysis.Chapter08.Escaping
import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Mathlib.Topology.ExtremallyDisconnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology TopologicalSpace Chapter02 Chapter08
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev p321_l04 := @Chapter08.problem_8_3_104
abbrev ConnectednessComparisonForBeta := @p321_l04 -- 321:4-5 | Beta preserves and reflects connectedness.
abbrev p321_l05 := Chapter08.problem_8_1_127_rationals
abbrev ConnectedRationalOnePointExtension := p321_l05 -- 321:5-6 | The one-point extension of the rationals is connected.

abbrev p319_l07 := ExtremallyDisconnected
abbrev OpenClosureProperty := p319_l07 -- 319:7-8 | Extremal disconnectedness. | ExtremallyDisconnected
abbrev p319_l09_a := @problem_2_5_106_a
abbrev DiscreteCase := @p319_l09_a -- 319:9 | The discrete case.
theorem p319_l09_b [IndiscreteTopology X] : ExtremallyDisconnected X := inferInstance
abbrev IndiscreteCase := @p319_l09_b -- 319:9 | The indiscrete case. | PreirreducibleSpace
abbrev p319_l10_a := problem_2_5_106_b
abbrev CofiniteCase := p319_l10_a -- 319:9-10 | The cofinite case.
abbrev p319_l10_b := problem_2_5_106_c
abbrev CocountableCase := p319_l10_b -- 319:10 | The cocountable case.

theorem theorem_14_1_1 :
    ExtremallyDisconnected X ↔ ∀ U V : Set X, IsOpen U → IsOpen V →
      Disjoint U V → Disjoint (closure U) (closure V) := by
  constructor
  · intro property U V first second disjoint
    exact ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen disjoint first second
  intro separate
  constructor
  intro U opened
  have apart := separate U (closure U)ᶜ opened isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure)
  rw [closure_compl] at apart
  exact interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset
    (disjoint_compl_right_iff_subset.mp apart))
abbrev OpenPairsSeparateAfterClosure := @theorem_14_1_1 -- 319:16-25 | Disjointness of closures for disjoint opens characterizes the property. | ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen

theorem p319_l14 : ¬ ExtremallyDisconnected ℝ := by
  intro property
  have apart := theorem_14_1_1.mp property (Ioo 0 1) (Ioo 1 2) isOpen_Ioo isOpen_Ioo
    (disjoint_left.mpr fun _ first second => first.2.not_ge second.1.le)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)] at apart
  exact disjoint_left.mp apart (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
abbrev AdjacentIntervalsObstructOpenClosures := p319_l14 -- 319:13-15 | Adjacent real intervals meet after closure.

theorem theorem_14_1_2 : ExtremallyDisconnected X ↔
    ∀ F G : Set X, IsClosed F → IsClosed G → F ∪ G = univ →
      interior F ∪ interior G = univ := by
  rw [theorem_14_1_1]
  constructor
  · intro separate F G first second cover
    have apart := separate Fᶜ Gᶜ first.isOpen_compl second.isOpen_compl
      (by rw [disjoint_iff_inter_eq_empty,← compl_union,cover,compl_univ])
    rwa [closure_compl,closure_compl,disjoint_iff_inter_eq_empty,← compl_union,
      compl_empty_iff] at apart
  intro cover U V first second apart
  have full := cover Uᶜ Vᶜ first.isClosed_compl second.isClosed_compl
    (by rw [← compl_inter,apart.inter_eq,compl_empty])
  rwa [interior_compl,interior_compl,← compl_inter,compl_univ_iff,
    ← disjoint_iff_inter_eq_empty] at full
abbrev ClosedBinaryCoverByInteriors := @theorem_14_1_2 -- 319:26-320:5 | Equivalent test using interiors of a two-member closed cover.

theorem problem_14_1_1 : ExtremallyDisconnected X ↔
    ∀ F : Set X, IsClosed F → IsClosed (interior F) := by
  constructor
  · intro property F closed
    simpa only [closure_compl,isOpen_compl_iff] using property.open_closure _ closed.isOpen_compl
  intro stable
  exact ⟨fun U opened => by
    simpa only [interior_compl,isClosed_compl_iff] using stable _ opened.isClosed_compl⟩
abbrev ClosedInteriorsTest := @problem_14_1_1 -- 322:54 | Complementary closed-interior characterization.

theorem extendClopen {A : Set X} (both : IsClopen A) :
    ∃ W : Set (Beta X), IsClopen W ∧ ∀ x, eta x ∈ W ↔ x ∈ A := by
  classical
  let code : C(X,Fin 2) := ⟨A.indicator fun _ => 1,both.continuous_indicator continuous_const⟩
  let extension := extendCompact code
  refine ⟨extension ⁻¹' {1},⟨isClosed_singleton.preimage extension.continuous,
    (isOpen_discrete _).preimage extension.continuous⟩,fun x => ?_⟩
  change extendCompact code (eta x) = 1 ↔ x ∈ A
  rw [extendCompact_eta]
  by_cases member : x ∈ A <;> simp [code,member]

theorem lemma_14_1_1 [T35Space X] [ExtremallyDisconnected X] :
    ExtremallyDisconnected (Beta X) := by
  constructor
  intro U opened
  obtain ⟨W,both,detect⟩ := extendClopen (X := X) (A := closure (eta ⁻¹' U))
    ⟨isClosed_closure,ExtremallyDisconnected.open_closure _ (opened.preimage etaContinuous)⟩
  have upper : U ⊆ W := by
    intro z member
    have alternative : z ∉ U ∨ z ∈ W :=
      etaDense.induction_on z (opened.isClosed_compl.union both.1)
        (fun x => or_iff_not_imp_left.mpr fun hit =>
          (detect x).mpr (subset_closure (not_not.mp hit)))
    exact alternative.resolve_left (not_not.mpr member)
  have lower : W ⊆ closure U := by
    intro z member
    have alternative : z ∉ W ∨ z ∈ closure U :=
      etaDense.induction_on z (both.2.isClosed_compl.union isClosed_closure)
        (fun x => or_iff_not_imp_left.mpr fun hit =>
          closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage etaContinuous)
            ((detect x).mp (not_not.mp hit)))
    exact alternative.resolve_left (not_not.mpr member)
  rw [Subset.antisymm (closure_minimal upper both.1) lower]
  exact both.2
abbrev BetaInheritsOpenClosures := @lemma_14_1_1 -- 320:6-22 | A clopen code extends to the evaluation compactification.

theorem example_14_1_1 [DiscreteTopology X] : ExtremallyDisconnected (Beta X) ∧
    (DiscreteTopology (Beta X) → Finite X) := by
  haveI := problem_2_5_106_a (X := X)
  exact ⟨lemma_14_1_1,fun discrete => by
    haveI : Finite (Beta X) := finite_of_compact_of_discrete
    exact Finite.of_injective eta etaEmbedding.injective⟩
abbrev DiscreteBetasAndFiniteness := @example_14_1_1 -- 320:25-31 | A discrete source has extremally disconnected beta, nondiscrete for infinite source.

theorem lemma_14_1_2 [ExtremallyDisconnected X] {e : Y → X} (continuous : Continuous e)
    (extend : ∀ U V : Set Y, IsOpen U → IsOpen V → Disjoint U V →
      ∃ G H : Set X, IsOpen G ∧ IsOpen H ∧ Disjoint G H ∧ U ⊆ e ⁻¹' G ∧ V ⊆ e ⁻¹' H) :
    ExtremallyDisconnected Y := by
  apply theorem_14_1_1.mpr
  intro U V first second apart
  obtain ⟨G,H,left,right,separate,inside,other⟩ := extend U V first second apart
  exact ((theorem_14_1_1.mp inferInstance G H left right separate).preimage e).mono
    (closure_minimal (inside.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage continuous))
    (closure_minimal (other.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage continuous))
abbrev AmbientSeparationCriterion := @lemma_14_1_2 -- 320:32-42 | Disjoint open extensions suffice for inheritance.

theorem theorem_14_1_3_i [ExtremallyDisconnected X] {S : Set X} (opened : IsOpen S) :
    ExtremallyDisconnected S := by
  apply lemma_14_1_2 continuous_subtype_val
  intro U V first second apart
  exact ⟨_,_,opened.isOpenMap_subtype_val U first,opened.isOpenMap_subtype_val V second,
    disjoint_image_of_injective Subtype.val_injective apart,subset_preimage_image _ _,
    subset_preimage_image _ _⟩
abbrev OpenInheritance := @theorem_14_1_3_i -- 320:45-53 | Open subspaces inherit the property.

theorem theorem_14_1_3_ii [ExtremallyDisconnected X] {e : Y → X} (emb : IsEmbedding e)
    (dense : DenseRange e) : ExtremallyDisconnected Y := by
  apply lemma_14_1_2 emb.continuous
  intro U V first second apart
  obtain ⟨G,left,rfl⟩ := emb.isInducing.isOpen_iff.mp first
  obtain ⟨H,right,rfl⟩ := emb.isInducing.isOpen_iff.mp second
  refine ⟨G,H,left,right,disjoint_left.mpr ?_,Subset.rfl,Subset.rfl⟩
  intro z inG inH
  obtain ⟨_,⟨hit,other⟩,x,rfl⟩ := mem_closure_iff.mp (dense z) _ (left.inter right) ⟨inG,inH⟩
  exact disjoint_left.mp apart (show x ∈ e ⁻¹' G from hit) other
abbrev DenseInheritance := @theorem_14_1_3_ii -- 320:45-61 | Dense embeddings reflect the property.

theorem theorem_14_1_3_iii [ExtremallyDisconnected X] {e : Y → X} {r : X → Y}
    (embedding : Continuous e) (projection : Continuous r) (fixes : Function.LeftInverse r e) :
    ExtremallyDisconnected Y := by
  apply lemma_14_1_2 embedding
  intro U V first second apart
  exact ⟨_,_,first.preimage projection,second.preimage projection,apart.preimage r,
    fun x member => show r (e x) ∈ U by rwa [fixes],fun x member =>
      show r (e x) ∈ V by rwa [fixes]⟩
abbrev RetractInheritance := @theorem_14_1_3_iii -- 320:45-68 | Retracts inherit the property.

theorem theorem_14_1_4 [T35Space X] : ExtremallyDisconnected (Beta X) ↔ ExtremallyDisconnected X :=
  ⟨fun _ => theorem_14_1_3_ii etaEmbedding etaDense,fun _ => lemma_14_1_1⟩
abbrev BetaOpenClosureEquivalence := @theorem_14_1_4 -- 321:7-12 | Beta preserves and reflects extremal disconnectedness.

theorem problem_14_1_4 {S : Set (Beta ℕ)} (inside : range eta ⊆ S) : ExtremallyDisconnected S := by
  haveI := (example_14_1_1 (X := ℕ)).1
  exact theorem_14_1_3_ii IsEmbedding.subtypeVal
    (show DenseRange (Subtype.val : S → Beta ℕ) by
      rw [DenseRange,Subtype.range_val]; exact Dense.mono inside etaDense)
abbrev IntermediateNaturalSubspaces := @problem_14_1_4 -- 323:21 | Every intermediate subspace of beta naturals is extremally disconnected.

theorem problem_14_1_101 : (∀ U V : Set X, Disjoint U V → Disjoint (closure U) (closure V)) ↔
    DiscreteTopology X := by
  constructor
  · intro separate
    exact discreteTopology_iff_forall_isClosed.mpr fun U => isClosed_of_closure_subset
      (disjoint_compl_right_iff_subset.mp
        ((separate U Uᶜ disjoint_compl_right).mono_right subset_closure))
  intro discrete U V apart
  rwa [(isClosed_discrete U).closure_eq,(isClosed_discrete V).closure_eq]
abbrev AllPairsTestDiscreteness := @problem_14_1_101 -- 323:22-23 | Dropping openness characterizes discrete spaces.

end Wilansky.TopologyForAnalysis.Chapter14
