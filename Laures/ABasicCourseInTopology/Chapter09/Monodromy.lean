import Laures.ABasicCourseInTopology.Chapter09.Discrete
import Laures.ABasicCourseInTopology.Chapter08.Counting
import Laures.ABasicCourseInTopology.Chapter07.Circle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Chapter07 Chapter08

variable {G X B : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [ContinuousSMul G X]
  {p : X → B} (bundle : Principal G p) {base : B}

def theorem_9_3_5_alpha (mark : Fiber p base) : G ≃ Fiber p base :=
  (Equiv.inv G).trans ((example_9_2_3_covering bundle).fiberEquivGroup mark).symm
abbrev MarkedFiberCoordinates := @theorem_9_3_5_alpha

def theorem_9_3_5_map (mark : Fiber p base) : FundamentalGroup B base →* G :=
  (MulEquiv.inv' G).symm.toMonoidHom.comp
    ((example_9_2_3_covering bundle).fundamentalGroupToMulOpposite mark)
abbrev MonodromyQuotient := @theorem_9_3_5_map

theorem p203_l19 (mark : Fiber p base) (loop : FundamentalGroup B base) :
    (MonodromyQuotient bundle mark loop)⁻¹ • mark.val =
      ((example_9_2_3_covering bundle).isCoveringMap.monodromy loop mark).val := by
  let cover := example_9_2_3_covering bundle
  change ((cover.fundamentalGroupToMulOpposite mark loop).unop⁻¹)⁻¹ • mark.val = _
  rw [inv_inv]
  exact cover.unop_fundamentalGroupToMulOpposite_smul
abbrev InverseLabelIsEndpoint := @p203_l19

theorem theorem_9_3_5 [PathConnectedSpace X] (point : X) :
    let mark : Fiber p (p point) := ⟨point,rfl⟩
    let induced := FundamentalGroup.map (⟨p,bundle.continuous⟩ : C(X,B)) point
    Function.Injective induced ∧ Function.Surjective (MonodromyQuotient bundle mark) ∧
      (MonodromyQuotient bundle mark).ker = induced.range ∧ induced.range.Normal := by
  let cover := example_9_2_3_covering bundle
  let mark : Fiber p (p point) := ⟨point,rfl⟩
  let induced := FundamentalGroup.map (⟨p,bundle.continuous⟩ : C(X,B)) point
  have kernel : (MonodromyQuotient bundle mark).ker = induced.range := by
    letI := cover.isCoveringMap.fundamentalGroupMulAction (p point)
    have image : imageAt cover.isCoveringMap mark = induced.range := by
      have same : FundamentalGroup.mapOfEq (x := point) (y := p point)
          (⟨p,bundle.continuous⟩ : C(X,B)) rfl = induced := by
        ext loop
        rw [FundamentalGroup.mapOfEq_apply]
        obtain ⟨path⟩ := loop
        rfl
      exact congrArg MonoidHom.range same
    rw [← image,theorem_8_3_5_stabilizer]
    ext loop
    change (MulEquiv.inv' G).symm (cover.fundamentalGroupToMulOpposite mark loop) = 1 ↔
      cover.isCoveringMap.monodromy loop mark = mark
    rw [← map_one (MulEquiv.inv' G).symm,(MulEquiv.inv' G).symm.injective.eq_iff]
    exact cover.fundamentalGroupToMulOpposite_eq_one_iff
  exact ⟨theorem_8_3_5_injective cover.isCoveringMap point,
    (MulEquiv.inv' G).symm.surjective.comp (cover.fundamentalGroupToMulOpposite_surjective mark),
    kernel,by rw [← kernel]; infer_instance⟩
abbrev DiscretePrincipalExactSequence := @theorem_9_3_5

def corollary_9_3_6 [SimplyConnectedSpace X] (mark : Fiber p base) : FundamentalGroup B base ≃* G :=
  ((example_9_2_3_covering bundle).fundamentalGroupEquiv mark).trans (MulEquiv.inv' G).symm
abbrev SimplyConnectedTotalLoopGroup := @corollary_9_3_6

theorem p203_l36 (mark : Fiber p base) (g : G) (loop : FundamentalGroup B base) :
    MonodromyQuotient bundle ⟨g • mark.val,(bundle.over g _).trans mark.property⟩ loop =
      g * MonodromyQuotient bundle mark loop * g⁻¹ := by
  let cover := example_9_2_3_covering bundle
  let translated : Fiber p base := ⟨g • mark.val,(bundle.over g _).trans mark.property⟩
  apply inv_injective
  apply bundle.cancel (x := translated.val)
  rw [p203_l19 bundle translated,mul_inv_rev,mul_inv_rev,inv_inv]
  change (cover.isCoveringMap.monodromy loop (cover.toPermFiber base g mark)).val =
    (g * ((MonodromyQuotient bundle mark loop)⁻¹ * g⁻¹)) • (g • mark.val)
  rw [mul_smul,mul_smul,inv_smul_smul,p203_l19]
  exact congrArg Subtype.val (cover.monodromy_toPermFiber (γ := loop) (e := mark) (g := g))
abbrev ChangingMarkConjugates := @p203_l36

def example_9_3_7_circle (point : Circle) : FundamentalGroup Circle point ≃* Multiplicative ℤ :=
  (exercise_7_1_111 point).symm
abbrev CircleLoopGroup := example_9_3_7_circle

abbrev example_9_3_7_projective := example_8_5_4_projective
abbrev ProjectiveLoopGroupInHigherDimension := example_9_3_7_projective

end Laures.ABasicCourseInTopology.Chapter09
