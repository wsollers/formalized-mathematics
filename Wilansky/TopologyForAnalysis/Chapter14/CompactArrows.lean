import Wilansky.TopologyForAnalysis.Chapter14.UniversalProducts
import Wilansky.TopologyForAnalysis.Chapter14.Gleason
import Mathlib.Topology.Category.Stonean.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory Topology Chapter08
universe u

abbrev example_14_3_8 := @CompHaus.Gleason
abbrev CompactProjectiveIffOpenClosures := @example_14_3_8 -- 331:41-54 | Projectivity of compact Hausdorff objects is exactly extremal disconnectedness. | CompHaus.Gleason
theorem example_14_3_6_a (X : CompHaus) [DiscreteTopology X] : Projective X :=
  (CompHaus.Gleason X).mpr p319_l09_a
abbrev CompactDiscreteProjective := @example_14_3_6_a -- 331:14-16 | Discrete compact objects are projective.
theorem example_14_3_6_b (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    Projective (CompHaus.of (Beta D)) :=
  (CompHaus.Gleason _).mpr (example_14_1_1 (X := D)).1
abbrev DiscreteBetaProjective := @example_14_3_6_b -- 331:17-21 | The compactification of an arbitrary discrete space is projective.

theorem example_14_3_7 (X : CompHaus.{u}) : Projective X ↔
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : DiscreteTopology D),
      CategoricalRetract X (CompHaus.of (Beta D)) := by
  constructor
  · intro projective
    let D := Discretization X
    let change : D ≃ X := WithTopology.equiv X ⊥
    let extend := extendCompact (⟨change,continuous_of_discreteTopology⟩ : C(D,X))
    let r : CompHaus.of (Beta D) ⟶ X := CompHausLike.ofHom _ extend
    haveI : Epi r := (CompHaus.epi_iff_surjective r).mpr fun x =>
      ⟨eta (change.symm x),(extendCompact_eta _ _).trans (change.apply_symm_apply x)⟩
    exact ⟨D,inferInstance,inferInstance,r,theorem_14_3_1 r⟩
  rintro ⟨D,t,discrete,retract⟩
  haveI := example_14_3_6_b D
  exact theorem_14_3_2 retract
abbrev ProjectivesRetractOfDiscreteBeta := example_14_3_7 -- 331:32-40 | Extend the identity on the discretized carrier and split the resulting surjection.

theorem problem_14_3_10 {X Y : CompHaus} (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f :=
  CompHausLike.isIso_of_bijective f
    ⟨(CompHausLike.mono_iff_injective f).mp inferInstance,
      (CompHaus.epi_iff_surjective f).mp inferInstance⟩
abbrev CompactBimorphismInvertible := @problem_14_3_10 -- 333:43-44 | Bijections between compact Hausdorff spaces give isomorphisms. | CompHausLike.isIso_of_bijective
theorem problem_14_3_101_compact : Balanced CompHaus.{u} :=
  ⟨fun f _ _ => problem_14_3_10 f⟩
abbrev CompactHausdorffBalanced := problem_14_3_101_compact -- 334:18-21 | The compact Hausdorff category is balanced.
theorem problem_14_3_104 {X Y : CompHaus} (f : X ⟶ Y) [Epi f] : IsQuotientMap f :=
  (CompHausLike.isClosedMap f).isQuotientMap f.hom.hom.continuous
    ((CompHaus.epi_iff_surjective f).mp inferInstance)
abbrev CompactEpimorphismsAreQuotientMaps := @problem_14_3_104 -- 334:27-30 | Closed continuous surjections give the quotient topology. | IsClosedMap.isQuotientMap
theorem problem_14_3_120 : CategoryTheory.Injective (CompHaus.of unitInterval) := by
  constructor
  intro X Y f i monic
  let test : C(X,ℝ) := ⟨fun x => (f x).val,continuous_subtype_val.comp f.hom.hom.continuous⟩
  have closed := i.hom.hom.continuous.isClosedEmbedding ((CompHausLike.mono_iff_injective i).mp monic)
  obtain ⟨g,inside,agrees⟩ := test.exists_extension_forall_mem_of_isClosedEmbedding
    (t := unitInterval) (fun x => (f x).property) ⟨0,by simp⟩ closed
  refine ⟨CompHausLike.ofHom _ ⟨fun y => ⟨g y,inside y⟩,g.continuous.subtype_mk _⟩,?_⟩
  apply ConcreteCategory.coe_ext
  exact funext fun x => Subtype.ext (congrFun agrees x)
abbrev IntervalInjectiveInCompactCategory := problem_14_3_120 -- 335:39 | Tietze extends the interval-valued test on a closed embedding. | ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding

abbrev TychonoffObjects := ObjectProperty.FullSubcategory (fun X : TopCat => T35Space X)
def forgetCompact : CompHaus.{u} ⥤ TychonoffObjects.{u} where
  obj X := ⟨X.toTop,inferInstanceAs (T35Space X)⟩
  map f := ObjectProperty.homMk f.hom

def betaArrows (X : TychonoffObjects.{u}) (Y : CompHaus.{u}) :
    (CompHaus.of (Beta X.obj) ⟶ Y) ≃ (X ⟶ forgetCompact.obj Y) where
  toFun f := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => f (eta x),f.hom.hom.continuous.comp etaContinuous⟩)
  invFun f := CompHausLike.ofHom _ (extendCompact (Y := Y) f.hom.hom)
  left_inv f := by
    apply ConcreteCategory.coe_ext
    exact etaDense.equalizer (extendCompact _).continuous f.hom.hom.continuous
      (funext fun x => extendCompact_eta _ x)
  right_inv f := by
    have agrees := @extendCompact_eta X.obj Y _ _ (inferInstanceAs (CompactSpace Y))
      (inferInstanceAs (T2Space Y)) f.hom.hom
    apply ObjectProperty.hom_ext
    ext x
    exact agrees x

def p332_l30 : TychonoffObjects.{u} ⥤ CompHaus.{u} :=
  Adjunction.leftAdjointOfEquiv (G := forgetCompact) betaArrows (fun _ _ _ _ _ => rfl)
abbrev BetaFunctor := p332_l30 -- 332:30-34 | The map on compactifications extends the composite with the target inclusion.
def problem_14_3_109 : BetaFunctor.{u} ⊣ forgetCompact :=
  Adjunction.adjunctionOfEquivLeft betaArrows (fun _ _ _ _ _ => rfl)
abbrev BetaAdjunction := problem_14_3_109 -- 334:45-48 | Extension and restriction to the dense evaluation image are inverse operations. | CategoryTheory.Adjunction.adjunctionOfEquivLeft

end Wilansky.TopologyForAnalysis.Chapter14
