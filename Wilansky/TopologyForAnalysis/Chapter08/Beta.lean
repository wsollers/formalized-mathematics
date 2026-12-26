import Wilansky.TopologyForAnalysis.Chapter08.Evaluation
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact
import Wilansky.TopologyForAnalysis.Chapter06.NonnormalPowers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter Chapter04 Chapter05
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem p166_l27 : T35Space X ↔ ∃ K : Type u, ∃ _ : TopologicalSpace K,
    CompactSpace K ∧ T2Space K ∧ ∃ e : X → K, IsEmbedding e :=
  ⟨fun _ => ⟨_,inferInstanceAs (TopologicalSpace (StoneCech X)),inferInstance,inferInstance,
    stoneCechUnit,isEmbedding_stoneCechUnit⟩,fun ⟨_,_,_,_,_,embedding⟩ => embedding.t35Space⟩
abbrev CompactHausdorffAmbientCriterion := @p166_l27

theorem lemma_8_3_1 [T35Space X] (g : C(EvaluationImage X,unitInterval)) :
    ∃ G : C(Cube C(X,unitInterval),unitInterval), ∀ z : EvaluationImage X, G z.val = g z := by
  let test : C(X,unitInterval) := ⟨fun x => g ⟨Evaluate x,mem_range_self x⟩,
    g.continuous.comp (evaluationContinuous.subtype_mk _)⟩
  refine ⟨⟨fun z => z test,continuous_apply test⟩,?_⟩
  rintro ⟨_,x,rfl⟩; rfl
abbrev ExtendIntervalMapAcrossEntireCube := @lemma_8_3_1

abbrev p166_l54 (X : Type*) [TopologicalSpace X] := ↥(closure (EvaluationImage X))
abbrev Beta := p166_l54
def p166_l55 (x : X) : Beta X := ⟨Evaluate x,subset_closure (mem_range_self x)⟩
abbrev eta := @p166_l55
abbrev CanonicalBetaMap := @p166_l55

instance betaCompact : CompactSpace (Beta X) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem etaContinuous : Continuous (eta (X := X)) := evaluationContinuous.subtype_mk _
theorem etaEmbedding [T35Space X] : IsEmbedding (eta (X := X)) :=
  theorem_8_2_1.codRestrict _ _
theorem etaDense : DenseRange (eta (X := X)) := by
  intro z
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  exact z.property

theorem p166_l56 [T35Space X] : CompactSpace (Beta X) ∧ T2Space (Beta X) ∧
    IsEmbedding (eta (X := X)) ∧ DenseRange (eta (X := X)) :=
  ⟨inferInstance,inferInstance,etaEmbedding,etaDense⟩
abbrev CompactHausdorffEvaluationClosure := @p166_l56

theorem p166_l57 (g : C(X,unitInterval)) :
    ∃ G : C(Beta X,unitInterval), ∀ x, G (eta x) = g x :=
  ⟨⟨fun z => z.val g,(continuous_apply g).comp continuous_subtype_val⟩,fun _ => rfl⟩
abbrev BetaExtendsIntervalTests := @p166_l57

theorem p167_l03 [T35Space X] [CompactSpace X] :
    closure (EvaluationImage X) = EvaluationImage X :=
  (isCompact_range evaluationContinuous).isClosed.closure_eq
abbrev CompactEvaluationAddsNoPoints := @p167_l03

def p167_l42 (g : C(X,Y)) (u : C(Y,unitInterval)) : C(X,unitInterval) := u.comp g
abbrev PullbackTest := @p167_l42
def p167_l43 (g : C(X,Y)) : C(Cube C(X,unitInterval),Cube C(Y,unitInterval)) :=
  ⟨fun h u => h (PullbackTest g u),continuous_pi fun _ => continuous_apply _⟩
abbrev SecondDualMap := @p167_l43

theorem p167_l44 (g : C(X,Y)) (x : X) :
    SecondDualMap g (Evaluate x) = Evaluate (g x) := rfl
abbrev SecondDualRespectsEvaluation := @p167_l44

theorem p167_l31 [CompactSpace Y] [T2Space Y] (g : C(X,Y)) (z : Beta X) :
    SecondDualMap g z.val ∈ EvaluationImage Y := by
  have closed : IsClosed (EvaluationImage Y) := (isCompact_range evaluationContinuous).isClosed
  refine closure_minimal (s := EvaluationImage X) ?_
    (closed.preimage (SecondDualMap g).continuous) z.property
  rintro _ ⟨x,rfl⟩
  exact mem_range_self (g x)
abbrev SecondDualLandsInCompactTargetImage := @p167_l31

def extendCompact [CompactSpace Y] [T2Space Y] (g : C(X,Y)) : C(Beta X,Y) :=
  let change : Y ≃ₜ EvaluationImage Y := theorem_8_2_1.toHomeomorph
  ⟨fun z => change.symm ⟨_,p167_l31 g z⟩,change.symm.continuous.comp
    (((SecondDualMap g).continuous.comp continuous_subtype_val).subtype_mk _)⟩

@[simp] theorem extendCompact_eta [CompactSpace Y] [T2Space Y] (g : C(X,Y)) (x : X) :
    extendCompact g (eta x) = g x :=
  (theorem_8_2_1 (X := Y)).toHomeomorph.symm_apply_apply (g x)

theorem lemma_8_3_2 [T35Space X] [CompactSpace Y] [T2Space Y] (g : C(X,Y)) :
    ∃ G : C(Beta X,Y), G ∘ eta = g :=
  ⟨extendCompact g,funext (extendCompact_eta g)⟩
abbrev ExtendCompactHausdorffValuedMap := @lemma_8_3_2

theorem theorem_8_3_1 [T35Space X] :
    CompactSpace (Beta X) ∧ T2Space (Beta X) ∧ IsEmbedding (eta (X := X)) ∧
    DenseRange (eta (X := X)) ∧ ∀ (K : Type v) [TopologicalSpace K] [CompactSpace K]
      [T2Space K] (g : C(X,K)), ∃ G : C(Beta X,K), G ∘ eta = g :=
  ⟨inferInstance,inferInstance,etaEmbedding,etaDense,fun _ _ _ _ => lemma_8_3_2⟩
abbrev StoneCechUniversalExtension := @theorem_8_3_1

theorem extensionRange [T2Space Y] {f : X → Y} (G : C(Beta X,Y)) (agreement : G ∘ eta = f) :
    range G = closure (range f) := by
  subst f
  refine Subset.antisymm ?_ (closure_minimal (range_comp_subset_range _ _)
    (isCompact_range G.continuous).isClosed)
  rintro _ ⟨z,rfl⟩
  exact etaDense.induction_on z (isClosed_closure.preimage G.continuous)
    (fun x => subset_closure (mem_range_self x))

theorem problem_8_3_1 [T35Space X] (f : C(X,ℝ)) (bounded : f ∈ BoundedContinuousFunctions X) :
    ∃ F : C(Beta X,ℝ), F ∘ eta = f := by
  obtain ⟨⟨b,upper⟩,⟨a,lower⟩⟩ := bounded
  let g : C(X,Icc a b) := ⟨fun x => ⟨f x,lower (mem_range_self x),upper (mem_range_self x)⟩,
    f.continuous.subtype_mk _⟩
  obtain ⟨G,agrees⟩ := lemma_8_3_2 g
  exact ⟨⟨fun z => (G z).val,continuous_subtype_val.comp G.continuous⟩,
    funext fun x => congrArg Subtype.val (congrFun agrees x)⟩
abbrev ExtendBoundedRealFunctions := @problem_8_3_1

theorem problem_8_3_2 [T35Space X] {f : C(X,ℝ)} (unbounded : f ∉ BoundedContinuousFunctions X) :
    ¬ ∃ F : C(Beta X,ℝ), F ∘ eta = f := by
  rintro ⟨F,agrees⟩
  have inside : range f ⊆ range F := by rw [← agrees]; exact range_comp_subset_range _ _
  exact unbounded ⟨(compactBounds F).1.mono inside,(compactBounds F).2.mono inside⟩
abbrev UnboundedFunctionsCannotExtend := @problem_8_3_2

theorem problem_8_3_5 [T35Space X] {A K : Set X} (closed : IsClosed A) (compact : IsCompact K)
    (apart : Disjoint A K) : CompletelySeparated A K := by
  have separate : Disjoint (closure (eta '' A)) (eta '' K) := by
    apply disjoint_left.mpr
    rintro _ adherent ⟨x,hit,rfl⟩
    have member : x ∈ closure A := by
      rw [etaEmbedding.closure_eq_preimage_closure_image]; exact adherent
    exact disjoint_left.mp apart (closed.closure_subset member) hit
  obtain ⟨f,zero,one,bounds⟩ := theorem_4_2_11 isClosed_closure
    (compact.image etaContinuous).isClosed separate
  exact ⟨⟨f ∘ eta,f.continuous.comp etaContinuous⟩,
    fun _ hit => zero (subset_closure (mem_image_of_mem _ hit)),
    fun _ hit => one (mem_image_of_mem _ hit),fun _ => bounds _⟩
abbrev CompactVersusClosedCompleteSeparation := @problem_8_3_5

theorem problem_8_3_101 : T4Space (Beta (ℝ → ℕ)) ∧
    IsEmbedding (eta (X := ℝ → ℕ)) ∧ ¬ T4Space (ℝ → ℕ) :=
  ⟨inferInstance,etaEmbedding,fun _ => Chapter06.problem_6_7_202 inferInstance⟩
abbrev TFourNotHereditary := problem_8_3_101

theorem problem_8_3_105 [T35Space X] :
    LocallyCompactSpace X ↔ IsOpen (range (eta (X := X))) := by
  rw [etaEmbedding.toHomeomorph.locallyCompactSpace_iff]
  exact ⟨fun _ => theorem_5_4_13 etaDense,fun opened => theorem_5_4_12 opened⟩
abbrev LocallyCompactExactlyOpenInBeta := @problem_8_3_105

theorem etaOpen [T35Space X] [LocallyCompactSpace X] : IsOpenMap (eta (X := X)) :=
  (show IsOpenEmbedding (eta (X := X)) from
    ⟨etaEmbedding,problem_8_3_105.mp inferInstance⟩).isOpenMap

theorem problem_8_3_107 (n : ℕ) : IsOpen ({eta n} : Set (Beta ℕ)) := by
  simpa using etaOpen {n} (isOpen_discrete _)
abbrev NaturalPointsRemainIsolated := problem_8_3_107

theorem problem_8_3_111 (a b : ℝ) : IsOpen (eta '' Ioo a b) := etaOpen _ isOpen_Ioo
abbrev RealIntervalsOpenInBeta := problem_8_3_111

end Wilansky.TopologyForAnalysis.Chapter08
