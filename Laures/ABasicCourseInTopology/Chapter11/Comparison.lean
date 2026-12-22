import Laures.ABasicCourseInTopology.Chapter11.Horns
import Laures.ABasicCourseInTopology.Chapter09.HigherGroups
import Laures.ABasicCourseInTopology.Chapter06.Counterexamples
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite Chapter03 Chapter06
open scoped SSet.modelCategoryQuillen unitInterval ContinuousMap
universe u

theorem componentLabels (X : SSet.{u}) {D : Type*} (label : ZerothHomotopy (Glued X) → D)
    [TopologicalSpace D] :
    Continuous (fun point : Glued X => label (ZerothHomotopy.mk point)) := by
  apply (ContinuousOnSimplices _).mpr
  intro degree simplex
  let center : GeometricSimplex degree.len := stdSimplex.vertex 0
  have constant : (fun point : Glued X => label (ZerothHomotopy.mk point)) ∘ chart simplex =
      fun _ => label (ZerothHomotopy.mk (chart simplex center)) := by
    funext weights
    obtain ⟨path⟩ := PathConnectedSpace.joined weights center
    exact congrArg label (ZerothHomotopy.sound (path.map (chart simplex).continuous))
  rw [constant]
  exact continuous_const

theorem p235_l23 (X : SSet.{u}) : ¬ Nonempty (SineSpace ≃ₕ Glued X) := by
  rintro ⟨equivalence⟩
  letI : ConnectedSpace SineSpace := isConnected_iff_connectedSpace.mp ConnectedSineSpace
  letI : TopologicalSpace (ZerothHomotopy (Glued X)) := ⊥
  letI : DiscreteTopology (ZerothHomotopy (Glued X)) := ⟨rfl⟩
  apply SineConnectivityProfile.2.1
  intro first second
  have equal : ZerothHomotopy.mk first = ZerothHomotopy.mk second := by
    apply (ComponentsHomotopyInvariant equivalence).injective
    exact ConstantIntoDiscrete _ ((componentLabels X id).comp equivalence.continuous)
      first second
  exact Quotient.exact equal
abbrev SineNotRealizableUpToHomotopy := p235_l23

theorem p235_l25 (space : TopCat.{u}) (n : ℕ) :
    (Δ[n + 1] : SSet.{u}) ≠ SingularFunctor.obj space := by
  intro equality
  apply PositiveSimplexNotFibrant n
  rw [equality]
  exact SingularSetIsKan space
abbrev NotEveryDiagramIsSingular := p235_l25

abbrev p235_l28 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (map : C(X,Y)) :=
  Chapter09.AcyclicMap map
abbrev WeakEquivalence := @p235_l28

theorem p236_l05 : ¬ Nonempty (SineSpace ≃ₕ Bool) := by
  rintro ⟨equivalence⟩
  letI : ConnectedSpace SineSpace := isConnected_iff_connectedSpace.mp ConnectedSineSpace
  have fixed (point : Bool) : equivalence (equivalence.invFun point) = point := by
    obtain ⟨homotopy⟩ := equivalence.right_inv
    exact PathPreservesDiscreteValue (ContinuousMap.id _) ⟨homotopy.evalAt point⟩
  have same := ConstantIntoDiscrete _ equivalence.continuous
    (equivalence.invFun true) (equivalence.invFun false)
  exact Bool.false_ne_true.symm ((fixed _).symm.trans (same.trans (fixed _)))
abbrev SineNotZeroSphere := p236_l05

def p236_l11 (space : TopCat.{u}) : SSet.toTop.obj (SingularFunctor.obj space) ⟶ space :=
  (sSetTopAdj.homEquiv _ _).symm (𝟙 _)
abbrev SingularEvaluation := p236_l11

theorem p236_l37_counterexample :
    ¬ Nonempty (Glued (Λ[1, 0] : SSet.{u}) ≃ₜ I) := by
  rintro ⟨equivalence⟩
  have unique (point : Walls ({0}ᶜ : Set (Fin 2))) :
      stdSimplexHomeomorphUnitInterval point.val = 0 := by
    obtain ⟨index, other, zero⟩ := point.property
    have different : index ≠ 0 := other
    obtain rfl : index = 1 := (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) index different
    exact Subtype.ext zero
  let toInterval := (RealizedHorn (0 : Fin 2)).symm.trans equivalence
  have equal := stdSimplexHomeomorphUnitInterval.injective
    ((unique (toInterval.symm 0)).trans (unique (toInterval.symm 1)).symm)
  have endpoints : (0 : I) = 1 := toInterval.symm.injective (Subtype.ext equal)
  exact zero_ne_one (show (0 : ℝ) = 1 from congrArg Subtype.val endpoints)
abbrev OneHornIsNotAnInterval := p236_l37_counterexample

theorem p237_l16 {source target : TopCat.{u}} (projection : source ⟶ target) :
    KanFibration (SingularFunctor.map projection) ↔
      ∀ n : ℕ, ∀ index : Fin (n + 2),
        HasLiftingProperty (SSet.toTop.map Λ[n + 1, index].ι) projection := by
  rw [KanFibration, p236_l23, SSet.modelCategoryQuillen.fibration_iff]
  constructor
  · intro lifts n index
    exact (sSetTopAdj.hasLiftingProperty_iff _ projection).mpr
      (lifts _ (SSet.modelCategoryQuillen.horn_ι_mem_J _ index))
  · intro lifts left right inclusion member
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at member
    obtain ⟨n, ⟨index⟩⟩ := member
    exact (sSetTopAdj.hasLiftingProperty_iff _ projection).mp (lifts n index)
abbrev LiftingAgainstRealizedHorns := @p237_l16

end Laures.ABasicCourseInTopology.Chapter11
