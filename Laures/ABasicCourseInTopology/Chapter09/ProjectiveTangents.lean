import Laures.ABasicCourseInTopology.Chapter09.SphereTangents

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter08 Set Topology
open scoped InnerProductSpace

def tangentAntipode (n : ℕ) : Flip (SphereTangent n) where
  f point := ⟨((antipode n).f (foot point),-point.val.2),by
    change ⟪-(foot point).val,-point.val.2⟫_ℝ = 0
    rw [inner_neg_left,inner_neg_right,neg_neg]
    exact point.property⟩
  continuousFlip := (((antipode n).continuousFlip.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd.neg).subtype_mk _
  twice point := Subtype.ext (Prod.ext ((antipode n).twice _) (neg_neg _))
  free point same := (antipode n).free (foot point) (congrArg foot same)

abbrev exercise_9_4_158_model (n : ℕ) := (tangentAntipode n).base
abbrev ProjectiveTangent := exercise_9_4_158_model

variable {n : ℕ}

def projectiveFoot : C(ProjectiveTangent n,RealProjective n) where
  toFun := Quotient.lift (fun point => sphereLine n (foot point)) (by
    intro left right same
    exact (lineRel n _ _).mpr (same.imp (congrArg foot) (congrArg foot)))
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    ((example_2_4_12 n).2.continuous.comp continuous_subtype_val.fst)

private def sliceHomeomorphism {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (involution : Flip X) {projection : X → B} (quotient : IsQuotientMap projection)
    (relation : ∀ left right, projection left = projection right ↔
      left = right ∨ left = involution.f right) {patch : Set X}
    (openPatch : IsOpen patch) (separated : ∀ x ∈ patch, involution.f x ∉ patch) :
    ↥patch ≃ₜ ↥(projection '' patch) := by
  have embedding : IsOpenEmbedding (patch.restrict projection) := by
    refine .of_continuous_injective_isOpenMap (quotient.continuous.comp continuous_subtype_val)
      (fun left right equal => ?_)
      ((involution.openProjection quotient relation).comp openPatch.isOpenMap_subtype_val)
    rcases (relation _ _).mp equal with same|opposite
    · exact Subtype.ext same
    · exact (separated _ right.property (opposite ▸ left.property)).elim
  exact embedding.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    ext base
    exact ⟨fun ⟨point,image⟩ => ⟨point,point.property,image⟩,
      fun ⟨point,member,image⟩ => ⟨⟨point,member⟩,image⟩⟩))

variable (pivot : Fin (n+1))

def positiveCap : Set ↥(UnitSphere n) := {base | 0 < base.val pivot}
def projectivePatch := sphereLine n '' positiveCap pivot

lemma capOpen : IsOpen (positiveCap pivot) :=
  isOpen_lt continuous_const (by fun_prop : Continuous (fun base : UnitSphere n => base.val pivot))

lemma capSeparated (base) (member : base ∈ positiveCap pivot) :
    (antipode n).f base ∉ positiveCap pivot := by
  change 0 < base.val pivot at member
  change ¬ 0 < -(base.val pivot)
  exact not_lt.mpr (neg_nonpos.mpr member.le)

lemma tangentSaturation :
    (tangentAntipode n).π '' (foot ⁻¹' positiveCap pivot) =
      projectiveFoot ⁻¹' projectivePatch pivot := by
  ext orbit
  obtain ⟨point,rfl⟩ := Quotient.exists_rep orbit
  constructor
  · rintro ⟨representative,inside,same⟩
    exact ⟨foot representative,inside,congrArg projectiveFoot same⟩
  · rintro ⟨base,inside,same⟩
    rcases (lineRel n base (foot point)).mp same with rfl|opposite
    · exact ⟨point,inside,rfl⟩
    · have oppositeInside : (antipode n).f (foot point) ∈ positiveCap pivot := by
        rw [← opposite]
        exact inside
      exact ⟨(tangentAntipode n).f point,oppositeInside,
        ((tangentAntipode n).same _ _).mpr (.inr rfl)⟩

def projectiveChart : ↥(projectiveFoot ⁻¹' projectivePatch pivot) ≃ₜ
    ↥(projectivePatch pivot) × (Fin n → ℝ) :=
  let bases := sliceHomeomorphism (antipode n) (example_2_4_12 n).2 (lineRel n)
    (capOpen pivot) (capSeparated pivot)
  let vectors := sliceHomeomorphism (tangentAntipode n) isQuotientMap_quotient_mk'
    (tangentAntipode n).same ((capOpen pivot).preimage
      (show Continuous (foot (n := n)) from continuous_subtype_val.fst))
    (fun point member => capSeparated pivot (foot point) member)
  ((vectors.trans (Homeomorph.setCongr (tangentSaturation pivot))).symm.trans
    (spherePatchChart pivot (positiveCap pivot) (fun _ inside => ne_of_gt inside))).trans
      (bases.prodCongr (Homeomorph.refl _))

theorem exercise_9_4_158 (n : ℕ) :
    (∀ pivot : Fin (n+1), IsOpen (projectivePatch pivot)) ∧
    (∀ line : RealProjective n, ∃ pivot, line ∈ projectivePatch pivot) ∧
    ∀ (pivot : Fin (n+1)) (point : ↥(projectiveFoot ⁻¹' projectivePatch pivot)),
      (projectiveChart pivot point).1.val = projectiveFoot point.val := by
  refine ⟨fun index => (example_2_4_12 n).1 _ (capOpen index),?_,?_⟩
  · intro line
    obtain ⟨base,rfl⟩ := (example_2_4_12 n).2.surjective line
    obtain ⟨index,nonzero⟩ := p204_l24 base
    rcases lt_or_gt_of_ne nonzero with below|above
    · exact ⟨index,(antipode n).f base,neg_pos.mpr below,(lineRel n _ _).mpr (.inr rfl)⟩
    · exact ⟨index,base,above,rfl⟩
  · intro index point
    let vectors := sliceHomeomorphism (tangentAntipode n) isQuotientMap_quotient_mk'
      (tangentAntipode n).same ((capOpen index).preimage
        (show Continuous (foot (n := n)) from continuous_subtype_val.fst))
      (fun vector member => capSeparated index (foot vector) member)
    let identify := vectors.trans (Homeomorph.setCongr (tangentSaturation index))
    exact congrArg (fun orbit => projectiveFoot orbit.val) (identify.apply_symm_apply point)
abbrev ProjectiveTangentAtlas := exercise_9_4_158

end Laures.ABasicCourseInTopology.Chapter09
