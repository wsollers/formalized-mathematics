import Wilansky.TopologyForAnalysis.Chapter04.Maps
import Wilansky.TopologyForAnalysis.Chapter04.Separation
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Metrizable.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter02 Chapter04
universe u
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev p085_l04 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Nonempty (X ≃ₜ Y)
abbrev Homeomorphic := p085_l04

theorem p085_l06 (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : Homeomorphic X X ∧
    (Homeomorphic X Y → Homeomorphic Y X) ∧
    (Homeomorphic X Y → Homeomorphic Y Z → Homeomorphic X Z) :=
  ⟨⟨.refl X⟩, fun ⟨change⟩ => ⟨change.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩
abbrev HomeomorphismEquivalenceLaws := p085_l06

theorem p085_l14 (change : X ≃ₜ Y) (S : Set X) : IsOpen S ↔ IsOpen (change '' S) :=
  change.isOpen_image.symm
abbrev OpennessUnderHomeomorphism := @p085_l14

def p085_l17 (change : X ≃ₜ Y) : Opens X ≃ Opens Y where
  toFun U := ⟨change '' (U : Set X), change.isOpenMap _ U.isOpen⟩
  invFun V := ⟨change ⁻¹' (V : Set Y), V.isOpen.preimage change.continuous⟩
  left_inv U := SetLike.coe_injective (change.preimage_image _)
  right_inv V := SetLike.coe_injective (change.image_preimage _)
abbrev CorrespondenceOfOpenFamilies := @p085_l17

abbrev SpaceProperty := (A : Type u) → [TopologicalSpace A] → Prop

def p085_l31 (property : SpaceProperty.{u}) :=
  ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B],
    (A ≃ₜ B) → property A → property B
abbrev TopologicalInvariant := p085_l31

theorem p085_l10 {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {property : SpaceProperty.{u}} (invariant : TopologicalInvariant property)
    (change : A ≃ₜ B) : property A ↔ property B :=
  ⟨invariant change, invariant change.symm⟩
abbrev InvariantsCannotDistinguish := @p085_l10

theorem p085_l21_hausdorff : TopologicalInvariant (fun A [_] => T2Space A) := by
  intro A B topologyA topologyB change separated
  exact change.t2Space
abbrev HausdorffInvariant := @p085_l21_hausdorff

theorem p085_l21_discrete : TopologicalInvariant (fun A [_] => DiscreteTopology A) := by
  intro A B topologyA topologyB change discrete
  exact change.discreteTopology
abbrev DiscretenessInvariant := @p085_l21_discrete

theorem p085_l22 : DiscreteTopology X ↔ ∀ U : Set X, IsOpen U :=
  ⟨fun _ => isOpen_discrete, fun opened =>
    discreteTopology_iff_isOpen_singleton.2 fun _ => opened _⟩
abbrev AllSubsetsOpenCriterion := @p085_l22

theorem p086_l03 : TopologicalInvariant (fun A [_] => Nat.card A = 5) := by
  intro A B topologyA topologyB change size
  exact (Nat.card_congr change.toEquiv).symm.trans size
abbrev FivePointsInvariant := @p086_l03

def p086_l19 {P : Type*} [TopologicalSpace P] (first : P ≃ₜ X) (second : P ≃ₜ Y) :
    X ≃ₜ Y := first.symm.trans second
abbrev SynchronizedParametrizations := @p086_l19

theorem p086_l47 (A : Type*) : ¬ @Homeomorphic ℝ A inferInstance .cofinite := by
  letI : TopologicalSpace A := .cofinite
  rintro ⟨change⟩
  letI : Infinite A := Infinite.of_injective change change.injective
  exact p067_l26 A change.t2Space
abbrev LineNotCofinite := p086_l47

def p087_l07 {A : Type u} [TopologicalSpace A] (property : SpaceProperty.{u}) (S : Set A) :=
  property S
abbrev SubspaceProperty := @p087_l07

theorem p087_l14 : IsOpen (Ioo (0 : ℝ) 1) ∧
    Homeomorphic (Ioo (0 : ℝ) 1) ((Ioo (0 : ℝ) 1) ×ˢ ({0} : Set ℝ)) ∧
    ¬ IsOpen ((Ioo (0 : ℝ) 1) ×ˢ ({0} : Set ℝ)) := by
  let horizontal : Ioo (0 : ℝ) 1 ≃ₜ ((Ioo (0 : ℝ) 1) ×ˢ ({0} : Set ℝ)) :=
    { toFun := fun x => ⟨(x,0),x.property,rfl⟩
      invFun := fun point => ⟨point.val.1,point.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun point => Subtype.ext (Prod.ext rfl (Eq.symm point.property.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨isOpen_Ioo,⟨horizontal⟩,fun opened => ?_⟩
  have vertical := opened.preimage (show Continuous (fun y : ℝ => ((1:ℝ)/2,y)) by fun_prop)
  have single : IsOpen ({0} : Set ℝ) := by
    have midpoint : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have slice : (fun y : ℝ => ((1:ℝ)/2,y)) ⁻¹' (Ioo (0:ℝ) 1 ×ˢ ({0} : Set ℝ)) = {0} := by
      ext y
      exact ⟨fun onSlice => onSlice.2,fun atZero => ⟨midpoint,atZero⟩⟩
    rwa [slice] at vertical
  exact (dense_compl_singleton (0 : ℝ)).inter_open_nonempty _ single
    (singleton_nonempty _) |>.elim fun _ member => member.2 member.1
abbrev OpennessDependsOnAmbientSpace := p087_l14

theorem p087_l16 {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {property : SpaceProperty.{u}} (invariant : TopologicalInvariant property)
    {S : Set A} {T : Set B} (change : S ≃ₜ T) :
    SubspaceProperty property S → SubspaceProperty property T := invariant change
abbrev TransportSubspaceProperty := @p087_l16

theorem problem_5_1_2 {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {map : A → B} (preserves : IsometryInto map) : IsEmbedding map :=
  ⟨preserves.2.isUniformInducing.isInducing, preserves.1⟩
abbrev SemimetricIsometryEmbedding := @problem_5_1_2

theorem problem_5_1_5 : ∃ (D : Set Unit) (S : Set Bool), Dense D ∧
    Homeomorphic D S ∧ ¬ Dense S := by
  let change : (univ : Set Unit) ≃ₜ ({true} : Set Bool) :=
    { toFun := fun _ => ⟨true,rfl⟩
      invFun := fun _ => ⟨(),trivial⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨_,_,dense_univ,⟨change⟩,fun dense => ?_⟩
  have member := dense false
  rw [isClosed_singleton.closure_eq] at member
  contradiction
abbrev DensityDependsOnAmbientSpace := problem_5_1_5

theorem problem_5_1_102 :
    TopologicalInvariant (fun A [_] => PseudoMetrizableSpace A) := by
  intro A B topologyA topologyB change metrizable
  exact change.symm.isInducing.pseudoMetrizableSpace
abbrev SemimetrizabilityInvariant := @problem_5_1_102

def p087_l51 (A : Type*) [topology : TopologicalSpace A] :=
  ∃ distance : PseudoMetricSpace A, distance.toUniformSpace.toTopologicalSpace = topology ∧
    ∃ bound : ℝ, ∀ x y : A, distance.dist x y ≤ bound
abbrev BoundedSemimetrizable := p087_l51

theorem problem_5_1_103 : TopologicalInvariant (fun A [_] => BoundedSemimetrizable A) := by
  rintro A B topologyA topologyB change ⟨distance,rfl,bound,bounded⟩
  letI := distance
  exact ⟨change.symm.isInducing.comapPseudoMetricSpace,rfl,bound,
    fun x y => bounded (change.symm x) (change.symm y)⟩
abbrev BoundedSemimetrizabilityInvariant := @problem_5_1_103

end Wilansky.TopologyForAnalysis.Chapter05
