import Laures.ABasicCourseInTopology.Chapter06.Contractions
import Laures.ABasicCourseInTopology.Chapter05.HalfPlane

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter05 ContinuousMap UpperHalfPlane
open scoped MatrixGroups

private def removeTranslation (g : SL(2,ℝ)) : SL(2,ℝ) :=
  (g • I).toSL2R⁻¹ * g

private theorem removeTranslation_continuous : Continuous removeTranslation :=
  (continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv.mul continuous_id

def rotationPart : C(SL(2,ℝ),↥rotations) :=
  ⟨fun g => ⟨I.toSL2R * removeTranslation g,by
    change (I.toSL2R * removeTranslation g) • I = I
    have e : removeTranslation g • I = I := by
      rw [removeTranslation,mul_smul]
      exact inv_smul_eq_iff.mpr (toSL2R_smul_I _).symm
    rw [mul_smul,e,toSL2R_smul_I]⟩,
    by
      apply Continuous.subtype_mk
      exact continuous_const.mul removeTranslation_continuous⟩

def exercise_6_3_106 : ↥rotations ≃ₕ SL(2,ℝ) where
  toFun := ⟨Subtype.val,continuous_subtype_val⟩
  invFun := rotationPart
  left_inv := sameMap fun g => Subtype.ext (by
    change I.toSL2R * ((g.val • I).toSL2R⁻¹ * g.val) = g.val
    rw [show g.val • I = I from g.property,mul_inv_cancel_left])
  right_inv := by
    obtain ⟨c,hc⟩ := id_nullhomotopic ℍ
    obtain ⟨H⟩ := ((p121_l29 (X := ℍ) I c).mpr (PathConnectedSpace.joined _ _)).trans hc.symm
    exact ⟨{
      toFun := fun z => (H (z.1,z.2 • I)).toSL2R * removeTranslation z.2
      continuous_toFun := (continuous_toSL2R.comp (H.continuous.comp
        (continuous_fst.prodMk (continuous_snd.smul continuous_const)))).mul
          (removeTranslation_continuous.comp continuous_snd)
      map_zero_left := fun g => by rw [H.apply_zero] <;> rfl
      map_one_left := fun g => by simp [removeTranslation] }⟩
abbrev RotationInclusionEquivalence := exercise_6_3_106

end Laures.ABasicCourseInTopology.Chapter06
