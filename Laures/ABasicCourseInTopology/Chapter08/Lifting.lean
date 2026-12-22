import Laures.ABasicCourseInTopology.Chapter08.Category
import Laures.ABasicCourseInTopology.Chapter07.Groupoids

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Topology Set FundamentalGroup
open scoped unitInterval
variable {X B Z : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Z]
  {p : X → B}

theorem p169_l36 (coveringMap : Covering p) : IsSeparatedMap p ∧ IsClosed p.pullbackDiagonal :=
  ⟨coveringMap.isSeparatedMap,isSeparatedMap_iff_isClosed_diagonal.mp coveringMap.isSeparatedMap⟩
abbrev ClosedRelativeDiagonal := @p169_l36

theorem p169_l40 (coveringMap : Covering p) (f g : C(Z,X)) (sameProjection : p ∘ f = p ∘ g) :
    IsClopen {z | f z = g z} :=
  ⟨coveringMap.isSeparatedMap.isClosed_eqLocus f.continuous g.continuous sameProjection,
   coveringMap.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus f.continuous g.continuous sameProjection⟩
abbrev LiftAgreementClopen := @p169_l40

theorem theorem_8_2_1 [ConnectedSpace Z] (coveringMap : Covering p) (f g : C(Z,X))
    (sameProjection : p ∘ f = p ∘ g) (z : Z) (agreeAtPoint : f z = g z) : f = g :=
  ContinuousMap.ext (congrFun (coveringMap.eq_of_comp_eq f.continuous g.continuous sameProjection z agreeAtPoint))
abbrev EqualLiftsFromOnePoint := @theorem_8_2_1

theorem p170_l20 (coveringMap : Covering p) (basePath : C(I,B)) (x : X) (initialCondition : basePath 0 = p x) :
    ∃! A : C(I,X), p ∘ A = basePath ∧ A 0 = x :=
  ⟨coveringMap.liftPath basePath x initialCondition,⟨coveringMap.liftPath_lifts ..,coveringMap.liftPath_zero ..⟩,
    fun A => (coveringMap.eq_liftPath_iff' initialCondition).mpr⟩
abbrev UniquePathLift := @p170_l20

theorem p170_l29 {J F : Type*} [TopologicalSpace J] [PreconnectedSpace J]
    [TopologicalSpace F] [DiscreteTopology F] (G : J × Z → F) (H : C(J × Z,B))
    (t : J) (continuousInTime : ∀ z, Continuous (fun s => G (s,z))) :
    Continuous (fun w => (H w,G w)) ↔ Continuous (fun z => G (t,z)) := by
  constructor
  · exact fun continuousPair => continuousPair.snd.comp (continuous_const.prodMk continuous_id)
  intro continuousSlice
  have independentOfTime : G = (fun z => G (t,z)) ∘ Prod.snd := by
    funext w
    exact ((IsLocallyConstant.iff_continuous _).mpr (continuousInTime w.2)).apply_eq_of_preconnectedSpace w.1 t
  exact H.continuous.prodMk (independentOfTime.symm ▸ (continuousSlice.comp continuous_snd))
abbrev OneSliceSuffices := @p170_l29

theorem theorem_8_2_2 (coveringMap : Covering p) (f : C(Z,X)) (H : C(I × Z,B))
    (initialCondition : ∀ z, H (0,z) = p (f z)) :
    ∃! F : C(I × Z,X), p ∘ F = H ∧ ∀ z, F (0,z) = f z :=
  ⟨coveringMap.liftHomotopy H f initialCondition,
    ⟨coveringMap.liftHomotopy_lifts ..,coveringMap.liftHomotopy_zero H f initialCondition⟩,
    fun F => (coveringMap.eq_liftHomotopy_iff' initialCondition F).mpr⟩
abbrev LiftDeformation := @theorem_8_2_2

theorem p171_l04 (coveringMap : Covering p) (f : C(Z,X)) (H : C(I × Z,B))
    (initialCondition : ∀ z, H (0,z) = p (f z)) (z : Z) :
    {t : I | ∃ U ∈ 𝓝 (t,z), ContinuousOn (fun w : I × Z =>
      coveringMap.liftPath (⟨fun s => H (s,w.2),by fun_prop⟩ : C(I,B)) (f w.2) (initialCondition w.2) w.1) U} =
      univ := by
  exact eq_univ_of_forall fun _ =>
    ⟨univ,Filter.univ_mem,(coveringMap.liftHomotopy H f initialCondition).continuous.continuousOn⟩
abbrev AllTimesAreGood := @p171_l04

theorem corollary_8_2_3 (coveringMap : Covering p) :
    (FundamentalGroupoid.map ⟨p,coveringMap.continuous⟩).Faithful where
  map_injective {x y} := coveringMap.injective_path_homotopic_map x.as y.as
abbrev FaithfulPathFunctor := @corollary_8_2_3

theorem p171_l31 (coveringMap : Covering p) (b : B) (x y : Fiber p b) (a : Path x y) : x = y := by
  have constantPath := coveringMap.const_of_comp (continuous_subtype_val.comp a.continuous)
    (fun s t => (a s).property.trans (a t).property.symm) 0 1
  simpa using (Subtype.ext constantPath : a 0 = a 1)
abbrev NoVerticalMotion := @p171_l31

theorem p171_l35 [PathConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (coveringMap : Covering p) (f : C(Z,B)) (z : Z) (x : X) (markedPointOver : p x = f z) :
    (∃ F : C(Z,X), F z = x ∧ p ∘ F = f) ↔
      (FundamentalGroup.map f z).range ≤ (mapOfEq ⟨p,coveringMap.continuous⟩ markedPointOver).range := by
  constructor
  · rintro ⟨F,rfl,liftEquation⟩
    have factorization : f = (⟨p,coveringMap.continuous⟩ : C(X,B)).comp F := ContinuousMap.ext (congrFun liftEquation.symm)
    subst f
    rintro _ ⟨a,rfl⟩
    refine ⟨FundamentalGroup.map F z a,?_⟩
    rw [mapOfEq_apply]
    obtain ⟨a⟩ := a
    rfl
  · exact fun rangeInclusion => (coveringMap.existsUnique_continuousMap_lifts_of_range_le markedPointOver rangeInclusion).exists
abbrev SubgroupLiftingCriterion := @p171_l35

theorem surjectiveOfPathConnectedBase [Nonempty X] [PathConnectedSpace B] (coveringMap : Covering p) :
    Function.Surjective p := by
  intro b
  let startPoint := Classical.arbitrary X
  let basePath := (PathConnectedSpace.joined (p startPoint) b).somePath
  exact ⟨coveringMap.liftPath basePath startPoint basePath.source 1,(congrFun (coveringMap.liftPath_lifts basePath startPoint basePath.source) 1).trans basePath.target⟩

theorem exercise_8_2_136 [PathConnectedSpace X] [SimplyConnectedSpace B]
    (coveringMap : Covering p) : IsHomeomorph p := by
  refine isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨coveringMap.isQuotientMap (surjectiveOfPathConnectedBase coveringMap),?_⟩
  intro x y sameProjection
  let joiningPath := (PathConnectedSpace.joined x y).somePath
  let projectedLoop : Path.Homotopic.Quotient (p x) (p y) := .mk (joiningPath.map coveringMap.continuous)
  have trivialTransport : coveringMap.monodromy projectedLoop ⟨x,rfl⟩ = ⟨x,sameProjection⟩ :=
    coveringMap.monodromy_eq_of_map_eq (.refl x) (Subsingleton.elim _ _)
  exact congrArg Subtype.val (trivialTransport.symm.trans (coveringMap.monodromy_map (.mk joiningPath)))
abbrev SimplyConnectedBaseRigid := @exercise_8_2_136

end Laures.ABasicCourseInTopology.Chapter08
