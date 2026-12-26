import Wilansky.TopologyForAnalysis.Chapter08.Saturation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter03 Chapter04 Chapter05
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def problem_8_6_122_def (x : X) (test : C(X,ℝ)) := test x
abbrev RealEvaluation := @problem_8_6_122_def

theorem problem_8_6_122_embedding [T35Space X] : IsEmbedding (RealEvaluation (X := X)) := by
  have regular : Continuous (RealEvaluation (X := X)) := continuous_pi fun test => test.continuous
  let realTest (test : C(X,unitInterval)) : C(X,ℝ) :=
    ⟨fun x => test x,continuous_subtype_val.comp test.continuous⟩
  let clip (p : C(X,ℝ) → ℝ) : Cube C(X,unitInterval) :=
    fun test => projIcc _ _ zero_le_one (p (realTest test))
  have continuousClip : Continuous clip :=
    continuous_pi fun test => continuous_projIcc.comp (continuous_apply (realTest test))
  have agrees : clip ∘ RealEvaluation = Evaluate (X := X) := by
    funext x test
    exact projIcc_of_mem zero_le_one (test x).property
  have composite : IsEmbedding (clip ∘ RealEvaluation) := agrees.symm ▸ theorem_8_2_1
  exact ⟨IsInducing.of_comp regular continuousClip composite.isInducing,
    fun _ _ equal => composite.injective (congrArg clip equal)⟩
abbrev RealEvaluationEmbedding := @problem_8_6_122_embedding

theorem problem_8_6_122_extension : CEmbedded (RealEvaluation (X := X)) :=
  fun f => ⟨⟨fun p => p f,continuous_apply f⟩,rfl⟩
abbrev CoordinateProjectionExtendsEveryRealTest := @problem_8_6_122_extension

theorem problem_8_6_122_closure :
    Realcompact (↥(closure (range (RealEvaluation (X := X))))) :=
  problem_8_6_110 (theorem_8_6_5 (fun _ => problem_8_6_2)) isClosed_closure
abbrev RealEvaluationClosureRealcompact := @problem_8_6_122_closure

theorem problem_8_6_122 [T35Space X] :
    Realcompact X ↔ ∃ A : Type u, ∃ e : X → (A → ℝ), IsClosedEmbedding e := by
  constructor
  · intro real
    let D := closure (range (RealEvaluation (X := X)))
    let e : X → D := liftTo subset_closure
    have embedding : IsEmbedding e := problem_8_6_122_embedding.codRestrict _ _
    have dense : DenseRange e := by
      intro y
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
      exact y.property
    have extension : CEmbedded e := by
      intro f
      obtain ⟨F,agrees⟩ := problem_8_6_122_extension f
      exact ⟨⟨fun y => F y.val,F.continuous.comp continuous_subtype_val⟩,agrees⟩
    obtain ⟨r,fixes⟩ := theorem_8_6_4 embedding dense extension X real (ContinuousMap.id X)
    have inverse : e ∘ r = id := dense.equalizer (embedding.continuous.comp r.continuous)
      continuous_id (funext fun x => congrArg e (congrFun fixes x))
    refine ⟨C(X,ℝ),RealEvaluation,problem_8_6_122_embedding,closure_subset_iff_isClosed.mp ?_⟩
    intro p hit
    exact ⟨r ⟨p,hit⟩,congrArg Subtype.val (congrFun inverse ⟨p,hit⟩)⟩
  · rintro ⟨A,e,closed⟩
    let h := closed.isEmbedding.toHomeomorph
    exact lemma_8_6_3 (problem_8_6_110 (theorem_8_6_5 (fun _ => problem_8_6_2))
      closed.isClosed_range) ⟨h,h.continuous⟩ ⟨h.symm,h.symm.continuous⟩ h.symm_apply_apply
abbrev RealcompactExactlyClosedInRealPower := @problem_8_6_122

variable [T35Space X]

theorem problem_8_6_201_closed :
    Realcompact (↥(range ((↑) : ℚ → ℝ))) ∧ ¬ IsClosed (range ((↑) : ℚ → ℝ)) := by
  refine ⟨theorem_8_6_3,fun closed => ?_⟩
  obtain ⟨x,irrational⟩ := dense_irrational.nonempty
  exact irrational (closed.closure_subset (Rat.denseRange_cast x))
abbrev RealcompactRationalCopyNotClosed := problem_8_6_201_closed

theorem problem_8_6_201_connected : PreconnectedSpace (↥(Upsilon X)) ↔ PreconnectedSpace X := by
  refine ⟨fun connected => problem_8_3_104.mp ?_,fun _ =>
    upsilonDense.preconnectedSpace upsilonContinuous⟩
  have dense : DenseRange (Subtype.val : Upsilon X → Beta X) :=
    denseRange_subtype_val.mpr (fun z => closure_mono p180_l43 (etaDense z))
  exact dense.preconnectedSpace continuous_subtype_val
abbrev RealcompactificationReflectsConnectedness := @problem_8_6_201_connected

theorem problem_8_6_201_open [LocallyCompactSpace X] :
    IsOpen (range (upsilonMap (X := X))) := by
  haveI : LocallyCompactSpace (range (upsilonMap (X := X))) :=
    upsilonEmbedding.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  exact theorem_5_4_13 upsilonDense
abbrev LocallyCompactCopyOpenInRealcompactification := @problem_8_6_201_open

theorem problem_8_6_201_converse :
    IsOpen (range (upsilonMap (X := RationalCopy))) ∧ ¬ LocallyCompactSpace RationalCopy := by
  have real : Realcompact RationalCopy := theorem_8_6_3
  have onto : Function.Surjective (upsilonMap (X := RationalCopy)) := by
    intro z
    obtain ⟨x,equal⟩ := (show Upsilon RationalCopy ⊆ range eta from
      (show Upsilon RationalCopy = range eta from real).le) z.property
    exact ⟨x,Subtype.ext equal⟩
  exact ⟨onto.range_eq.symm ▸ isOpen_univ,p104_l51.2⟩
abbrev OpenInRealcompactificationDoesNotImplyLocalCompactness := problem_8_6_201_converse

theorem problem_8_6_201_sigma [SigmaCompactSpace X] :
    FSigmaSet (range (upsilonMap (X := X))) := by
  have small := upsilonEmbedding.isSigmaCompact_iff.mp (isSigmaCompact_univ (X := X))
  rw [image_univ] at small
  obtain ⟨K,compact,covers⟩ := small
  refine ⟨range K,countable_range _,?_,by rwa [sUnion_range]⟩
  rintro _ ⟨n,rfl⟩; exact (compact n).isClosed
abbrev SigmaCompactCopyFSigmaInRealcompactification := @problem_8_6_201_sigma

theorem problem_8_6_201_first {x : X} (first : FirstCountableAt x) :
    FirstCountableAt (upsilonMap x) := by
  obtain ⟨B,small,basis⟩ := (p047_l27 x).mp first
  exact (p047_l27 _).mpr ⟨_,small.image _,transferCharacter upsilonEmbedding upsilonDense basis⟩
abbrev RealcompactificationPreservesCountableCharacter := @problem_8_6_201_first

theorem problem_8_6_201_character (x : X) : PointCharacter x = PointCharacter (upsilonMap x) :=
  denseCharacter upsilonEmbedding upsilonDense x
abbrev RealcompactificationPreservesCharacter := @problem_8_6_201_character

end Wilansky.TopologyForAnalysis.Chapter08
