import Wilansky.TopologyForAnalysis.Chapter08.Comparison
import Wilansky.TopologyForAnalysis.Chapter04.ZeroSets
import Wilansky.TopologyForAnalysis.Chapter04.DenseRestrictions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Chapter04
universe u v w
variable {S : Type u} {X : Type v} {Y : Type w}
  [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] {e : S → X}

def p175_l14 (e : S → X) := ∀ f : C(S,ℝ), f ∈ BoundedContinuousFunctions S →
  ∃ F : C(X,ℝ), F ∘ e = f
abbrev CStarEmbedded := @p175_l14
def p175_l16 (e : S → X) := ∀ f : C(S,ℝ), ∃ F : C(X,ℝ), F ∘ e = f
abbrev CEmbedded := @p175_l16
def p175_l44 (e : S → X) := ∀ (K : Type w) [TopologicalSpace K] [CompactSpace K] [T2Space K]
  (f : C(S,K)), ∃ F : C(X,K), F ∘ e = f
abbrev KEmbedded := @p175_l44.{u,v,w}

theorem example_8_5_2_a (real : CEmbedded e) : CStarEmbedded e := fun f _ => real f
abbrev RealExtensionImpliesBoundedExtension := @example_8_5_2_a
theorem example_8_5_2_b [T35Space S] : CStarEmbedded (eta (X := S)) := problem_8_3_1
abbrev CStarEmbeddedInBeta := @example_8_5_2_b

theorem problem_8_5_101 [T35Space S] : CEmbedded (eta (X := S)) ↔ Pseudocompact S := by
  constructor
  · intro real f
    by_contra unbounded
    exact problem_8_3_2 unbounded (real f)
  · exact fun bounded f => problem_8_3_1 f (bounded f)
abbrev RealExtensionToBetaIffPseudocompact := @problem_8_5_101

theorem example_8_5_2_c : CStarEmbedded (eta (X := ℝ)) ∧ ¬ CEmbedded (eta (X := ℝ)) := by
  refine ⟨example_8_5_2_b,fun real => ?_⟩
  obtain ⟨b,upper⟩ := (problem_8_5_101.mp real (ContinuousMap.id ℝ)).1
  exact (lt_add_one b).not_ge (upper (mem_range_self (b + 1)))
abbrev BoundedExtensionStrictlyWeaker := example_8_5_2_c

theorem p175_l48 (compactTargets : KEmbedded.{u,v,0} e) : CStarEmbedded e := by
  rintro f ⟨⟨b,upper⟩,⟨a,lower⟩⟩
  let g : C(S,Icc a b) := ⟨fun x => ⟨f x,lower (mem_range_self x),upper (mem_range_self x)⟩,
    f.continuous.subtype_mk _⟩
  obtain ⟨G,agrees⟩ := compactTargets _ g
  exact ⟨⟨fun x => (G x).val,continuous_subtype_val.comp G.continuous⟩,
    funext fun x => congrArg Subtype.val (congrFun agrees x)⟩
abbrev CompactTargetsImplyCStarExtension := @p175_l48

theorem extendInterval (bounded : CStarEmbedded e) (f : C(S,unitInterval)) :
    ∃ F : C(X,unitInterval), F ∘ e = f := by
  let g : C(S,ℝ) := ⟨fun x => f x,continuous_subtype_val.comp f.continuous⟩
  obtain ⟨G,agrees⟩ := bounded g ⟨⟨1,by rintro _ ⟨x,rfl⟩; exact (f x).property.2⟩,
    ⟨0,by rintro _ ⟨x,rfl⟩; exact (f x).property.1⟩⟩
  refine ⟨⟨fun x => projIcc _ _ zero_le_one (G x),continuous_projIcc.comp G.continuous⟩,?_⟩
  funext x
  change projIcc _ _ zero_le_one (G (e x)) = f x
  rw [show G (e x) = (f x).val from congrFun agrees x]
  exact projIcc_of_mem _ (f x).property

theorem theorem_8_5_1 [T35Space X] (embedding : IsEmbedding e)
    (dense : DenseRange e) (bounded : CStarEmbedded e) : KEmbedded.{u,v,w} e := by
  intro K top compact separated f
  choose extend agrees using fun test : C(K,unitInterval) => extendInterval bounded (test.comp f)
  let assemble : X → Cube C(K,unitInterval) := fun x test => extend test x
  have regular : Continuous assemble := continuous_pi fun test => (extend test).continuous
  have equality (s : S) : assemble (e s) = Evaluate (f s) :=
    funext fun test => congrFun (agrees test) s
  have closed : IsClosed (EvaluationImage K) := (isCompact_range evaluationContinuous).isClosed
  have inside (x : X) : assemble x ∈ EvaluationImage K :=
    dense.induction_on x (closed.preimage regular)
      (fun s => ⟨f s,(equality s).symm⟩)
  let change := (theorem_8_2_1 (X := K)).toHomeomorph
  refine ⟨⟨fun x => change.symm ⟨assemble x,inside x⟩,
    change.symm.continuous.comp (regular.subtype_mk _)⟩,funext fun s => ?_⟩
  exact (congrArg change.symm (show (⟨_,inside (e s)⟩ : EvaluationImage K) =
    change (f s) from Subtype.ext (equality s))).trans (change.symm_apply_apply _)
abbrev DenseCStarExtendsCompactTargets := @theorem_8_5_1

theorem theorem_8_5_2 [T35Space S] (ambient : HausdorffCompactification e)
    (bounded : CStarEmbedded e) : EquivalentOver e eta := by
  haveI := ambient.1.1
  haveI := ambient.2
  obtain ⟨h,agrees⟩ := theorem_8_5_1 ambient.1.2.1 ambient.1.2.2 bounded (Beta S)
    ⟨eta,etaContinuous⟩
  exact theorem_8_4_3 ambient p172_l10 ⟨h,ontoOfDense h etaDense agrees,agrees⟩
    (theorem_8_4_2_b ambient)
abbrev BetaUniqueByBoundedExtension := @theorem_8_5_2

def liftTo {D : Set X} (inside : range e ⊆ D) (s : S) : D :=
  ⟨e s,inside (mem_range_self s)⟩

theorem liftDense {D : Set X} (inside : range e ⊆ D) (dense : DenseRange e) :
    DenseRange (liftTo inside) := by
  intro z
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  exact dense z.val

theorem intermediateExtension [T35Space S] {D : Set (Beta S)} (inside : range eta ⊆ D) :
    CStarEmbedded (Subtype.val : D → Beta S) := by
  intro f bounded
  let g : C(S,ℝ) := ⟨f ∘ liftTo inside,f.continuous.comp (etaContinuous.subtype_mk _)⟩
  have sub : range g ⊆ range f := range_comp_subset_range (liftTo inside) f
  obtain ⟨F,agrees⟩ := problem_8_3_1 g ⟨bounded.1.mono sub,bounded.2.mono sub⟩
  exact ⟨F,(liftDense inside etaDense).equalizer (F.continuous.comp continuous_subtype_val)
    f.continuous agrees⟩

theorem example_8_5_3 [T35Space S] {D : Set (Beta S)} (inside : range eta ⊆ D) :
    Dense D ∧ CStarEmbedded (Subtype.val : D → Beta S) ∧
      EquivalentOver (Subtype.val : D → Beta S) eta := by
  have dense : Dense D := Dense.mono inside etaDense
  exact ⟨dense,intermediateExtension inside,
    theorem_8_5_2 ⟨p172_l05 dense,inferInstance⟩ (intermediateExtension inside)⟩
abbrev IntermediateSubspacesHaveSameBeta := @example_8_5_3

theorem theorem_8_5_3 [NormalSpace X] {D : Set X} (closed : IsClosed D) :
    CEmbedded (Subtype.val : D → X) :=
  fun f => f.exists_extension' closed.isClosedEmbedding_subtypeVal
abbrev TietzeClosedRealExtension := @theorem_8_5_3

theorem corollary_8_5_1 [T35Space X] {D : Set X} (compact : IsCompact D) :
    CEmbedded (Subtype.val : D → X) := by
  intro f
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp compact
  have embedded := etaEmbedding.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ D))
  obtain ⟨F,agrees⟩ := f.exists_extension' (embedded.continuous.isClosedEmbedding embedded.injective)
  exact ⟨⟨F ∘ eta,F.continuous.comp etaContinuous⟩,agrees⟩
abbrev CompactSubsetsExtendRealMaps := @corollary_8_5_1

theorem example_8_5_1 [T35Space X] {D : Set X} (finite : D.Finite) :
    CEmbedded (Subtype.val : D → X) := corollary_8_5_1 finite.isCompact
abbrev FiniteSubsetsExtendRealMaps := @example_8_5_1

section Intervals
variable [NormalSpace X] {D : Set X} (closed : IsClosed D) (f : C(D,ℝ)) {a b : ℝ}
include closed

theorem problem_8_5_1 (order : a < b) (values : ∀ x, f x ∈ Ioo a b) :
    ∃ F : C(X,ℝ), (∀ x, F x ∈ Ioo a b) ∧ F ∘ Subtype.val = f :=
  f.exists_extension_forall_mem_of_isClosedEmbedding values (nonempty_Ioo.mpr order)
    closed.isClosedEmbedding_subtypeVal
abbrev TietzeOpenInterval := @problem_8_5_1

theorem problem_8_5_2_i (order : a ≤ b) (values : ∀ x, f x ∈ Icc a b) :
    ∃ F : C(X,ℝ), (∀ x, F x ∈ Icc a b) ∧ F ∘ Subtype.val = f :=
  f.exists_extension_forall_mem_of_isClosedEmbedding values (nonempty_Icc.mpr order)
    closed.isClosedEmbedding_subtypeVal
abbrev TietzeClosedInterval := @problem_8_5_2_i

theorem problem_8_5_2_ii (order : a < b) (values : ∀ x, f x ∈ Ico a b) :
    ∃ F : C(X,ℝ), (∀ x, F x ∈ Ico a b) ∧ F ∘ Subtype.val = f :=
  f.exists_extension_forall_mem_of_isClosedEmbedding values (nonempty_Ico.mpr order)
    closed.isClosedEmbedding_subtypeVal
abbrev TietzeHalfOpenInterval := @problem_8_5_2_ii

theorem p176_l31 (values : ∀ x, f x ∈ Icc (-2 : ℝ) 2) :
    ∃ F : C(X,ℝ), (∀ x, F x ∈ Icc (-2 : ℝ) 2) ∧ F ∘ Subtype.val = f :=
  problem_8_5_2_i closed f (by norm_num) values
abbrev ExtendWithClosedSymmetricBound := @p176_l31

theorem p177_l17 (values : ∀ x, f x ∈ Ioo (-2 : ℝ) 2) :
    ∃ F : C(X,ℝ), (∀ x, F x ∈ Ioo (-2 : ℝ) 2) ∧ F ∘ Subtype.val = f :=
  problem_8_5_1 closed f (by norm_num) values
abbrev ExtendWithStrictSymmetricBound := @p177_l17
end Intervals

theorem problem_8_5_3 (bounded : CStarEmbedded e) (f : C(S,ℝ))
    (bounds : f ∈ BoundedContinuousFunctions S) :
    ∃ F : C(X,ℝ), F ∈ BoundedContinuousFunctions X ∧ F ∘ e = f := by
  obtain ⟨F,agrees⟩ := bounded f bounds
  obtain ⟨⟨b,upper⟩,⟨a,lower⟩⟩ := bounds
  refine ⟨⟨fun x => min b (max a (F x)),continuous_const.min (continuous_const.max F.continuous)⟩,
    ⟨⟨b,?_⟩,⟨min b a,?_⟩⟩,?_⟩
  · rintro _ ⟨x,rfl⟩; exact min_le_left ..
  · rintro _ ⟨x,rfl⟩; exact min_le_min le_rfl (le_max_left ..)
  · funext x
    change min b (max a (F (e x))) = f x
    rw [show F (e x) = f x from congrFun agrees x,max_eq_right (lower (mem_range_self x)),
      min_eq_right (upper (mem_range_self x))]
abbrev ClipExtensionToBoundedMap := @problem_8_5_3

end Wilansky.TopologyForAnalysis.Chapter08
