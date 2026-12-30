import Laures.ABasicCourseInTopology.Chapter09.Retraction

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set
open scoped unitInterval

variable {N : Type} [Fintype N]

-- Along each ray from (2, center), exchange the top and the radial
-- exit. All centered coordinates scale by 1 / (radius * (2 - time)).
private def scale (z : I × (N → I)) : ℝ := radius z * (2 - z.1.val)

private lemma heightPositive (z : I × (N → I)) : 0 < 2 - z.1.val := by
  linarith [z.1.property.2]

private lemma scalePositive (z : I × (N → I)) : 0 < scale z :=
  mul_pos (radiusBounds z).1 (heightPositive z)

private def turnTime (z : I × (N → I)) : I :=
  ⟨2 - 1 / radius z,by
    obtain ⟨pos,bound⟩ := radiusBounds z
    have low : 1 - z.1.val / 2 ≤ radius z := weightBound z none
    constructor
    · rw [sub_nonneg,div_le_iff₀ pos]; linarith [z.1.property.2]
    · rw [sub_le_comm,le_div_iff₀ pos]; linarith⟩

private def turnAxis (z : I × (N → I)) (i : N) : I :=
  ⟨(1 + (2 * (z.2 i).val - 1) / scale z) / 2,by
    have large : radius z ≤ scale z :=
      le_mul_of_one_le_right (radiusBounds z).1.le (by linarith [z.1.property.2])
    have bound := abs_le.mp (show |2 * (z.2 i).val - 1| ≤ scale z from
      (weightBound z (some i)).trans large)
    have low : -1 ≤ (2 * (z.2 i).val - 1) / scale z :=
      (le_div_iff₀ (scalePositive z)).mpr (by linarith)
    have high : (2 * (z.2 i).val - 1) / scale z ≤ 1 :=
      (div_le_iff₀ (scalePositive z)).mpr (by linarith)
    constructor <;> linarith⟩

private def turn : C(I × (N → I),I × (N → I)) where
  toFun z := (turnTime z,turnAxis z)
  continuous_toFun := by
    have hs : Continuous (scale (N := N)) :=
      radiusContinuous.mul (continuous_const.sub continuous_fst.subtype_val)
    apply Continuous.prodMk
    · exact (continuous_const.sub (continuous_const.div radiusContinuous
        (fun z => (radiusBounds z).1.ne'))).subtype_mk _
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact (continuous_const.add (Continuous.div (by fun_prop) hs
        (fun z => (scalePositive z).ne'))).div_const _

private lemma turnHeight (z : I × (N → I)) : 2 - (turn z).1.val = 1 / radius z :=
  sub_sub_cancel 2 (1 / radius z)

private lemma turnCoordinate (z : I × (N → I)) (i : N) :
    2 * ((turn z).2 i).val - 1 = (2 * (z.2 i).val - 1) / scale z := by
  change 2 * ((1 + (2 * (z.2 i).val - 1) / scale z) / 2) - 1 = _
  ring

private lemma turnWeight (z : I × (N → I)) (face : Option N) :
    faceWeight face (turn z) = faceWeight face z / scale z := by
  cases face with
  | none =>
    change 1 - (turn z).1.val / 2 = (1 - z.1.val / 2) / scale z
    rw [show 1 - (turn z).1.val / 2 = (2 - (turn z).1.val) / 2 by ring,turnHeight,
      show 1 - z.1.val / 2 = (2 - z.1.val) / 2 by ring]
    have h := heightPositive z
    have hr := (radiusBounds z).1
    unfold scale
    field_simp
    <;> ring
  | some i =>
    change |2 * ((turn z).2 i).val - 1| = |2 * (z.2 i).val - 1| / scale z
    rw [turnCoordinate,abs_div,abs_of_pos (scalePositive z)]

private lemma turnRadius (z : I × (N → I)) : radius (turn z) = 1 / (2 - z.1.val) := by
  have formula : radius z / scale z = 1 / (2 - z.1.val) := by
    have h := heightPositive z
    have hr := (radiusBounds z).1
    unfold scale
    field_simp
  rw [← formula]
  apply le_antisymm
  · apply Finset.sup'_le
    intro face _
    rw [turnWeight]
    exact div_le_div_of_nonneg_right (weightBound z face) (scalePositive z).le
  · obtain ⟨face,_,attained⟩ := Finset.exists_mem_eq_sup'
      Finset.univ_nonempty (fun face => faceWeight face z)
    change radius z = faceWeight face z at attained
    exact (show radius z / scale z = faceWeight face (turn z) by
      rw [turnWeight,attained]).le.trans (weightBound _ _)

private lemma turnTwice (z : I × (N → I)) : turn (turn z) = z := by
  have second : scale (turn z) = 1 / scale z := by
    unfold scale
    rw [turnRadius,turnHeight,div_mul_div_comm,one_mul,mul_comm]
  apply Prod.ext
  · apply Subtype.ext
    have height := turnHeight (turn z)
    simp only [turnRadius,one_div,inv_inv] at height
    linarith
  · funext i
    apply Subtype.ext
    have coord := turnCoordinate (turn z) i
    have cancel (v : ℝ) : v / scale z / (1 / scale z) = v := by
      have pos := scalePositive z
      field_simp
    rw [turnCoordinate z i,second,cancel] at coord
    linarith

theorem figure_9_4 (N : Type) [Fintype N] :
    ∃ e : (I × (N → I)) ≃ₜ (I × (N → I)), e '' horn N = {z | z.1 = 0} := by
  let exchange : (I × (N → I)) ≃ₜ (I × (N → I)) :=
    { toFun := turn
      invFun := turn
      left_inv := turnTwice
      right_inv := turnTwice
      continuous_toFun := turn.continuous
      continuous_invFun := turn.continuous }
  let e := exchange.trans (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl _))
  refine ⟨e,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,h,rfl⟩
    change σ (turn z).1 = 0
    apply unitInterval.symm_eq_zero.mpr
    apply Subtype.ext
    change 2 - 1 / radius z = 1
    rw [radiusOnHorn h]
    norm_num
  · intro w
    obtain ⟨z,rfl⟩ := e.surjective w
    intro bottom
    change σ (turn z).1 = 0 at bottom
    have high := unitInterval.symm_eq_zero.mp bottom
    have full := turnRadius (turn z)
    rw [turnTwice,high] at full
    refine ⟨z,hornOfRadiusOne ?_,rfl⟩
    norm_num at full
    exact full
abbrev CubeHornAutomorphism := figure_9_4

end Laures.ABasicCourseInTopology.Chapter09
