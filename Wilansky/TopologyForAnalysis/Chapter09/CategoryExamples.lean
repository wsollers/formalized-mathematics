import Wilansky.TopologyForAnalysis.Chapter09.DenseCopies
import Wilansky.TopologyForAnalysis.Chapter04.Retractions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace Chapter04

private def axis := {p : ℝ × ℝ | p.2 = 0}
private def rationalAxis := {p : ℝ × ℝ | p.1 ∈ range ((↑) : ℚ → ℝ) ∧ p.2 = 0}
private def axisChart : ℝ ≃ₜ ↥axis where
  toFun x := ⟨(x,0), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (show p.val.2 = 0 from p.property).symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem p199_l43 : IsNowhereDense axis ∧ IsMeagre axis ∧ ¬ IsMeagre (univ : Set axis) := by
  have nowhere : IsNowhereDense axis := (isClosed_isNowhereDense_iff_compl.mpr
    ⟨(isClosed_eq continuous_snd continuous_const).isOpen_compl,
      (dense_compl_singleton (0:ℝ)).preimage isOpenMap_snd⟩).2
  haveI : BaireSpace (↥axis) := axisChart.symm.isOpenEmbedding.baireSpace
  haveI := Nonempty.intro (axisChart 0)
  exact ⟨nowhere, nowhere.isMeagre, not_isMeagre_of_isOpen isOpen_univ univ_nonempty⟩
abbrev AxisMeagreOnlyInPlane := p199_l43

theorem example_9_3_2 : IsNowhereDense rationalAxis ∧
    ¬ IsNowhereDense ((Subtype.val : axis → ℝ × ℝ) ⁻¹' rationalAxis) := by
  refine ⟨p199_l43.1.mono (fun _ member => member.2), ?_⟩
  have dense : Dense ((Subtype.val : axis → ℝ × ℝ) ⁻¹' rationalAxis) := by
    apply (show DenseRange axisChart from axisChart.surjective.denseRange).dense_of_mapsTo
      axisChart.continuous Rat.denseRange_cast
    exact fun _ member => ⟨member, rfl⟩
  haveI := Nonempty.intro (axisChart 0)
  simp [IsNowhereDense, dense.closure_eq]
abbrev RationalAxisThinInPlaneDenseOnAxis := example_9_3_2

private def trimmed := axisᶜ ∪ rationalAxis
private def traceAxis := (Subtype.val : trimmed → ℝ × ℝ) ⁻¹' axis

theorem problem_9_3_118_necessity :
    BaireSpace (↥trimmed) ∧ IsGδ traceAxis ∧ ¬ BaireSpace (↥traceAxis) := by
  have closed : IsClosed axis := isClosed_eq continuous_snd continuous_const
  have dense : Dense axisᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨closed, p199_l43.1⟩).2
  have all : Dense trimmed := dense.mono subset_union_left
  have baire : BaireSpace (↥trimmed) := by
    constructor
    intro G opened crowded
    choose U openU denseU equation using fun n =>
      exists_open_dense_of_open_dense_subtype all (opened n) (crowded n)
    rw [← all.isDenseInducing_val.dense_image]
    apply ((dense_iInter_of_isOpen_nat openU denseU).inter_of_isOpen_right
      dense closed.isOpen_compl).mono
    rintro p ⟨common, off⟩
    refine ⟨⟨p, .inl off⟩, mem_iInter.mpr fun n => ?_, rfl⟩
    rw [← equation]
    exact mem_iInter.mp common n
  let copy : ℚ → traceAxis := fun q =>
    ⟨⟨(q,0), .inr ⟨⟨q,rfl⟩, rfl⟩⟩, rfl⟩
  have embedded : IsEmbedding copy := IsEmbedding.of_comp
    (((Rat.isEmbedding_coe_real.continuous.prodMk continuous_const).subtype_mk _).subtype_mk _)
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    Rat.isEmbedding_coe_real
  have onto : Function.Surjective copy := by
    intro point
    obtain ⟨⟨q, hit⟩, zero⟩ := point.val.property.resolve_left (not_not.mpr point.property)
    exact ⟨q, Subtype.ext (Subtype.ext (Prod.ext hit zero.symm))⟩
  exact ⟨baire, (closed.preimage continuous_subtype_val).isGδ,
    fun instanceBaire => example_9_3_1_rationals
      (embedded.toHomeomorphOfSurjective onto).isOpenEmbedding.baireSpace⟩
abbrev ClosedGDeltaCanFailBaireInBaireMetricSpace := problem_9_3_118_necessity

private theorem nonBairePatch {S U : Set ℝ} (opened : IsOpen U) (inhabited : U.Nonempty)
    (agrees : ∀ x ∈ U, x ∈ S ↔ x ∈ range ((↑) : ℚ → ℝ)) : ¬ BaireSpace S := by
  intro baire
  let patch := (Subtype.val : S → ℝ) ⁻¹' U
  obtain ⟨x, inside, rational⟩ := dense_iff_inter_open.mp (show Dense (range ((↑) : ℚ → ℝ))
    from Rat.denseRange_cast) _ opened inhabited
  have small : patch.Countable := (countable_range ((↑) : ℚ → ℝ)).preimage
    (show Function.Injective (Subtype.val : S → ℝ) from Subtype.val_injective)
    |>.mono fun y member => (agrees _ member).mp y.property
  apply not_isMeagre_of_isOpen (opened.preimage continuous_subtype_val)
    (show patch.Nonempty from ⟨⟨x, (agrees x inside).mpr rational⟩, inside⟩)
  apply countableSmall small
  intro y belongs isolated
  obtain ⟨V, openV, trace⟩ := isOpen_induced_iff.mp isolated
  have member : y.val ∈ V := show y ∈ Subtype.val ⁻¹' V by rw [trace]; exact rfl
  have dense : Dense ((range ((↑) : ℚ → ℝ)) ∩ {y.val}ᶜ) :=
    (show Dense (range ((↑) : ℚ → ℝ)) from Rat.denseRange_cast).inter_of_isOpen_right
      (dense_compl_singleton _) isClosed_singleton.isOpen_compl
  obtain ⟨z, ⟨inU, inV⟩, cast, different⟩ := dense_iff_inter_open.mp dense _
    (opened.inter openV) ⟨y.val, belongs, member⟩
  let other : S := ⟨z, (agrees _ inU).mpr cast⟩
  exact different (congrArg Subtype.val (show other ∈ ({y} : Set S) by rw [← trace]; exact inV))

theorem problem_9_3_12 : ∃ A B : Set ℝ, A ∪ B = Icc 0 1 ∧ ¬ BaireSpace A ∧ ¬ BaireSpace B := by
  let half : ℝ := 1/2
  let Q := range ((↑) : ℚ → ℝ)
  let A := Icc (0:ℝ) 1 ∩ (Q ∪ Ici half)
  let B := Icc (0:ℝ) 1 ∩ (Q ∪ Iic half)
  refine ⟨A, B, Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    (fun x inside => ?_), nonBairePatch (U := Ioo 0 half) isOpen_Ioo
      (nonempty_Ioo.mpr (by norm_num [half])) ?_, nonBairePatch (U := Ioo half 1) isOpen_Ioo
      (nonempty_Ioo.mpr (by norm_num [half])) ?_⟩
  · exact (le_total half x).imp (fun higher => ⟨inside, .inr higher⟩)
      (fun lower => ⟨inside, .inr lower⟩)
  · rintro x ⟨positive, below⟩
    exact ⟨fun member => member.2.resolve_right below.not_ge,
      fun cast => ⟨⟨positive.le, below.le.trans (by norm_num [half])⟩, .inl cast⟩⟩
  · rintro x ⟨above, below⟩
    exact ⟨fun member => member.2.resolve_right above.not_ge,
      fun cast => ⟨⟨le_trans (by norm_num [half]) above.le, below.le⟩, .inl cast⟩⟩
abbrev SegmentUnionOfTwoNonBaireSubspaces := problem_9_3_12

-- Upper points are isolated. Every open trace on the lower copy brings its upper twins.
private def twins : TopologicalSpace (ℚ × Bool) where
  IsOpen U := IsOpen ((fun x : ℚ => (x,false)) ⁻¹' U) ∧ ∀ x, (x,false) ∈ U → (x,true) ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ => trivial⟩
  isOpen_inter _ _ first second := ⟨first.1.inter second.1,
    fun x both => ⟨first.2 x both.1, second.2 x both.2⟩⟩
  isOpen_sUnion family opens := by
    constructor
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun _ member => (opens _ member).1
    · rintro x ⟨U, member, inside⟩
      exact ⟨U, member, (opens _ member).2 x inside⟩

section
local instance : TopologicalSpace (ℚ × Bool) := twins
private def bottomCopy : Set (ℚ × Bool) := {p | p.2 = false}

private theorem twinsBaire : BaireSpace (ℚ × Bool) := by
  constructor
  intro G opened dense
  apply dense_iff_inter_open.mpr
  rintro U openU ⟨⟨x, flag⟩, inside⟩
  have top : (x,true) ∈ U := by
    cases flag
    · exact openU.2 x inside
    · exact inside
  have isolated : IsOpen ({(x,true)} : Set (ℚ × Bool)) :=
    ⟨by simp [Set.preimage], fun _ impossible => by cases impossible⟩
  refine ⟨(x,true), top, mem_iInter.mpr fun n => ?_⟩
  obtain ⟨y, same, member⟩ := dense_iff_inter_open.mp (dense n) _ isolated (singleton_nonempty _)
  exact (show y = (x,true) from same) ▸ member

private def lowerCopy : ℚ ≃ₜ ↥bottomCopy where
  toFun q := ⟨(q,false),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (show p.val.2 = false from p.property).symm)
  continuous_toFun := (show Continuous (fun q : ℚ => (q,false)) from
    ⟨fun _ opened => opened.1⟩).subtype_mk _
  continuous_invFun := (show Continuous (Prod.fst : ℚ × Bool → ℚ) from
    ⟨fun _ opened => ⟨opened, fun _ inside => inside⟩⟩).comp continuous_subtype_val

theorem problem_9_3_13_closed : BaireSpace (ℚ × Bool) ∧ IsClosed bottomCopy ∧
    ¬ BaireSpace (↥bottomCopy) := by
  refine ⟨twinsBaire, isOpen_compl_iff.mp ?_, fun baire =>
    example_9_3_1_rationals lowerCopy.isOpenEmbedding.baireSpace⟩
  exact ⟨by simp [bottomCopy, Set.preimage], fun _ impossible => (impossible rfl).elim⟩
abbrev ClosedSubspaceOfBaireNeedNotBeBaire := problem_9_3_13_closed

theorem problem_9_3_13_retract : BaireSpace (ℚ × Bool) ∧ Retract bottomCopy ∧
    ¬ BaireSpace (↥bottomCopy) := by
  have regular : Continuous (Prod.fst : ℚ × Bool → ℚ) :=
    ⟨fun _ opened => ⟨opened, fun _ inside => inside⟩⟩
  exact ⟨twinsBaire, ⟨lowerCopy ∘ Prod.fst, lowerCopy.continuous.comp regular,
    fun p => lowerCopy.apply_symm_apply p⟩, problem_9_3_13_closed.2.2⟩
abbrev BaireRetractMayFailBaire := problem_9_3_13_retract

end

theorem problem_9_3_103 : MetrizableSpace (ℚ ⊕ Unit) ∧ SecondInItself (ℚ ⊕ Unit) ∧
    ∃ U : Set (ℚ ⊕ Unit), IsOpen U ∧ U.Nonempty ∧ IsMeagre (univ : Set U) ∧ IsMeagre U := by
  let U := range (Sum.inl : ℚ → ℚ ⊕ Unit)
  have small : IsMeagre U := by
    simpa only [image_univ] using
      (IsOpenEmbedding.inl (Y := Unit)).isInducing.isMeagre_image rationalSmall
  have opened : IsOpen U := IsOpenEmbedding.inl.isOpen_range
  refine ⟨inferInstance, Or.inr ?_, U, opened, ⟨_, mem_range_self 0⟩,
    (problem_9_3_7 opened univ).mpr (by simpa using small), small⟩
  intro negligible
  have tiny := negligible.preimage_of_isOpenMap (continuous_inr (X := ℚ) (Y := Unit)) isOpenMap_inr
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty tiny
abbrev SecondCategorySpaceWithMeagreOpenPart := problem_9_3_103

end Wilansky.TopologyForAnalysis.Chapter09
