import Laures.ABasicCourseInTopology.Chapter09.Associated
import Laures.ABasicCourseInTopology.Chapter09.Discrete
import Laures.ABasicCourseInTopology.Chapter08.Powers
import Laures.ABasicCourseInTopology.Chapter08.KleinMotions
import Laures.ABasicCourseInTopology.Chapter07.SurfaceWords

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Chapter06 Chapter07 Chapter08 Topology
open scoped unitInterval Classical

namespace Reflection

local instance parityTopology : TopologicalSpace Parity := ⊥
local instance parityDiscrete : DiscreteTopology Parity := ⟨rfl⟩
abbrev flipLabel : Parity := Multiplicative.ofAdd 1

lemma twoCases (g : Parity) : g = 1 ∨ g = flipLabel := by
  have alternatives : g.toAdd = 0 ∨ g.toAdd = 1 := by
    generalize g.toAdd = residue
    fin_cases residue
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact alternatives.imp (fun equality => Multiplicative.toAdd.injective equality)
    (fun equality => Multiplicative.toAdd.injective equality)

def byInvolution {F : Type*} (reflect : F → F) (twice : Function.Involutive reflect) :
    MulAction Parity F where
  smul g value := if g = 1 then value else reflect value
  one_smul _ := if_pos rfl
  mul_smul g h value := by
    let act (label : Parity) (x : F) := if label = 1 then x else reflect x
    change act (g * h) value = act g (act h value)
    have distinct : flipLabel ≠ 1 := by decide
    have square : flipLabel * flipLabel = 1 := by decide
    rcases twoCases g with rfl|rfl <;> rcases twoCases h with rfl|rfl <;>
      simp [act,square,distinct,twice value]

private lemma parityOrbit {F : Type*} [MulAction Parity F] (left right : F) :
    left ∈ MulAction.orbit Parity right ↔ left = right ∨ left = flipLabel • right := by
  constructor
  · rintro ⟨g,rfl⟩
    rcases twoCases g with rfl|rfl
    · exact Or.inl (one_smul Parity right)
    · exact Or.inr rfl
  · rintro (rfl|flipped)
    · exact ⟨1,one_smul Parity _⟩
    · exact ⟨flipLabel,flipped.symm⟩

-- The base cover and the associated fiber can both be circles, but their actions differ.
def Root := Circle
instance : TopologicalSpace Root := (inferInstance : TopologicalSpace Circle)
def opposite (z : Root) : Root := @Neg.neg Circle _ z
instance : MulAction Parity Root := byInvolution opposite (fun z => @neg_neg Circle _ z)
instance : ContinuousSMul Parity Root := by
  constructor
  apply continuous_prod_of_discrete_left.mpr
  intro g
  rcases twoCases g with rfl|rfl
  · exact continuous_id
  · change Continuous (fun z : Circle => -z)
    exact continuous_neg

def square (z : Root) := PowerMap 2 (z : Circle)

private lemma sameSquare (z w : Circle) :
    z ^ (2 : ℤ) = w ^ (2 : ℤ) ↔ z = w ∨ z = -w := by
  rw [show (2 : ℤ) = ↑(2 : ℕ) from rfl,zpow_natCast,zpow_natCast]
  constructor
  · intro equal
    have complexEqual : (z : ℂ)^2 = (w : ℂ)^2 := by
      simpa using congrArg (fun a : Circle => (a : ℂ)) equal
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp complexEqual).imp Subtype.ext Subtype.ext
  · rintro (rfl|equality)
    · rfl
    · rw [equality]
      apply Subtype.ext
      change (-(w : ℂ))^2 = (w : ℂ)^2
      exact neg_sq _

theorem squarePrincipal : Principal Parity square := by
  apply principalOfQuotientCover
  apply (isQuotientCoveringMap_iff_isCoveringMap_and square Parity).mpr
  refine ⟨example_8_1_3_power 2,(Circle.isQuotientCoveringMap_zpow 2).surjective,
    inferInstance,isCancelSMul_iff_eq_one_of_smul_eq.mpr ?_,?_⟩
  · intro g point fixed
    rcases twoCases g with rfl|rfl
    · rfl
    exact (Circle.neg_ne_self (point : Circle) fixed).elim
  · intro z w
    exact (sameSquare z w).trans (parityOrbit z w).symm

local instance circleAction : MulAction Parity Circle := byInvolution Inv.inv inv_inv
local instance intervalAction : MulAction Parity I :=
  byInvolution unitInterval.symm unitInterval.symm_symm

local instance circleContinuous : ContinuousSMul Parity Circle := by
  constructor
  apply continuous_prod_of_discrete_left.mpr
  intro g
  rcases twoCases g with rfl|rfl
  · exact continuous_id
  · exact continuous_inv

local instance intervalContinuous : ContinuousSMul Parity I := by
  constructor
  apply continuous_prod_of_discrete_left.mpr
  intro g
  rcases twoCases g with rfl|rfl
  · exact continuous_id
  · exact unitInterval.continuous_symm

lemma faithful {F : Type*} [MulAction Parity F] (value : F) (moved : flipLabel • value ≠ value) :
    FaithfulSMul Parity F where
  eq_of_smul_eq_smul := by
    intro g h agree
    rcases twoCases g with rfl|rfl <;> rcases twoCases h with rfl|rfl
    · rfl
    · exact (moved ((agree value).symm.trans (one_smul _ _))).elim
    · exact (moved ((agree value).trans (one_smul _ _))).elim
    · rfl

end Reflection
open Reflection
attribute [local instance] parityTopology parityDiscrete circleAction intervalAction
  circleContinuous intervalContinuous

theorem exercise_9_2_154 :
    ∃ identify : AssociatedSpace Parity Root Circle ≃ₜ Klein,
      ∀ z : Root, ∀ value : Circle, identify (project Parity (z,value)) = fold (z,value) := by
  have sameOrbits (left right : Root × Circle) :
      project Parity left = project Parity right ↔ fold left = fold right := by
    rw [Quotient.eq,glide.same]
    exact parityOrbit left right
  obtain ⟨identify,formula⟩ := equalFiberHomeomorph (p096_l26 Parity)
    (show IsQuotientMap (fun pair : Root × Circle => fold pair) from isQuotientMap_quotient_mk') sameOrbits
  exact ⟨identify,fun z value => formula (z,value)⟩
abbrev SquareCoverAssociatedKlein := exercise_9_2_154

theorem figure_9_2 :
    ∃ identify : AssociatedSpace Parity Root I ≃ₜ stripFlip.base,
      ∀ z : Root, ∀ value : I, identify (project Parity (z,value)) = stripFlip.π (z,value) := by
  have sameOrbits (left right : Root × I) :
      project Parity left = project Parity right ↔ stripFlip.π left = stripFlip.π right := by
    rw [Quotient.eq,stripFlip.same]
    exact parityOrbit left right
  obtain ⟨identify,formula⟩ := equalFiberHomeomorph (p096_l26 Parity)
    (show IsQuotientMap (fun pair : Root × I => stripFlip.π pair) from isQuotientMap_quotient_mk') sameOrbits
  exact ⟨identify,fun z value => formula (z,value)⟩
abbrev StripAsReflectedInterval := figure_9_2

theorem example_9_1_9_strip :
    Nonempty (StructuredBundle Parity I (AssociatedProjection squarePrincipal I)) := by
  letI := faithful (0 : I) (show unitInterval.symm 0 ≠ 0 from by simp)
  exact structuredAssociated squarePrincipal
abbrev IntervalReflectionBundle := example_9_1_9_strip

theorem example_9_1_9_klein :
    Nonempty (StructuredBundle Parity Circle (AssociatedProjection squarePrincipal Circle)) := by
  let value : Circle := ⟨Complex.I,by simp [Submonoid.unitSphere]⟩
  have moved : flipLabel • value ≠ value := by
    intro fixed
    have equation : ((value⁻¹ : Circle) : ℂ) = value := congrArg Subtype.val fixed
    rw [Circle.coe_inv_eq_conj] at equation
    have imaginary := congrArg Complex.im equation
    norm_num [value] at imaginary
  letI := faithful value moved
  exact structuredAssociated squarePrincipal
abbrev ConjugationCircleBundle := example_9_1_9_klein

theorem example_9_1_5_strip : LocallyTrivial I (AssociatedProjection squarePrincipal I) :=
  p199_l16 squarePrincipal
abbrev MobiusIntervalCharts := example_9_1_5_strip

theorem figure_9_3 : LocallyTrivial Circle (AssociatedProjection squarePrincipal Circle) :=
  p199_l16 squarePrincipal
abbrev KleinCircleCharts := figure_9_3

-- A global chart would send the two plane motions into the abelian
-- winding lattice of the torus, even if we forget the projection.
theorem p192_l32 : ¬ TrivialProjection Circle (AssociatedProjection squarePrincipal Circle) := by
  rintro ⟨chart,_⟩
  obtain ⟨identify,_⟩ := exercise_9_2_154
  let e : Klein ≃ₜ Torus := identify.symm.trans chart
  let compare := (KleinMotions.loops kleinBasepoint).symm.trans
    ((corollary_7_1_17 e.toHomotopyEquiv kleinBasepoint).trans (p154_l36 (e kleinBasepoint)))
  apply KleinMotions.different
  apply compare.injective
  rw [map_mul,map_mul,mul_comm]
abbrev KleinCircleBundleNotTrivial := p192_l32

end Laures.ABasicCourseInTopology.Chapter09
