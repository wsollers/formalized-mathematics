import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Patching

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set

private abbrev square := UnitPolydisc 2
private abbrev figure := p049_l09 ({0} : Set (Fin 2)) (1/2) (1/2)

-- Dilate the pair of radii (|z|,1-|w|) so its maximum r becomes
-- 1 - t(1-r). Express both multipliers without dividing by |z| or |w|.
private def radiusPair (z : Space 2) := max ‖z 0‖ (1-‖z 1‖)
private def mulX (t : ℝ) (z : Space 2) := (1-t*(1-radiusPair z))/radiusPair z
private def mulY (t : ℝ) (z : Space 2) :=
  1 - (1-t)*(1-‖z 1‖)*(1-‖z 0‖)/(radiusPair z * max (1-‖z 0‖) ‖z 1‖)
private def radial (t : ℝ) (z : Space 2) : Space 2 := ![mulX t z • z 0,mulY t z • z 1]

private lemma figure_iff (z : Space 2) :
    z ∈ figure ↔ z ∈ square ∧ 1/2 < radiusPair z := by
  have e : ‖z 1‖ < (1 : ℝ)/2 ↔ 1/2 < 1-‖z 1‖ := by
    constructor <;> intro h <;> linarith
  simp only [one_div] at e
  simp [figure,square,p049_l09,Fin.forall_fin_two,radiusPair,lt_max_iff,e]

private lemma radius_bounds {z : Space 2} (h : z ∈ square) :
    0 < radiusPair z ∧ radiusPair z ≤ 1 ∧ 0 < max (1-‖z 0‖) ‖z 1‖ := by
  have e := p013_l32.mp h
  exact ⟨lt_max_of_lt_right (sub_pos.mpr (e 1)),
    max_le (e 0).le (sub_le_self _ (norm_nonneg _)),lt_max_of_lt_left (sub_pos.mpr (e 0))⟩

private lemma radial_cont (t : ℝ) : ContinuousOn (radial t) square := by
  intro z hz
  obtain ⟨hr,_,hv⟩ := radius_bounds hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  have r : radiusPair z ≠ 0 := hr.ne'
  have v : max (1-‖z 0‖) ‖z 1‖ ≠ 0 := hv.ne'
  have e : Continuous radiusPair := by unfold radiusPair; fun_prop
  have a : ContinuousAt (mulX t) z := by unfold mulX; exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.sub e.continuousAt))).div e.continuousAt r
  have b : ContinuousAt (mulY t) z := by
    unfold mulY radiusPair
    fun_prop (disch := exact mul_ne_zero r v)
  fin_cases i
  · exact a.smul (continuous_apply 0).continuousAt
  exact b.smul (continuous_apply 1).continuousAt

private lemma radial_laws {z : Space 2} (h : z ∈ square) {t : ℝ} (p : 0 < t)
    (q : 0 < 1-t*(1-radiusPair z)) :
    radial t z ∈ square ∧ radiusPair (radial t z) = 1-t*(1-radiusPair z) ∧
    ‖radial t z 0‖ = mulX t z * ‖z 0‖ ∧
    1-‖radial t z 1‖ = mulX t z * (1-‖z 1‖) ∧ 0 < mulY t z := by
  obtain ⟨a,b,c⟩ := radius_bounds h
  have l := p013_l32.mp h 0
  have m := p013_l32.mp h 1
  have r : 1-‖z 1‖ ≤ radiusPair z := le_max_right _ _
  have u : 0 < mulX t z := div_pos q a
  have v : mulX t z * radiusPair z = 1-t*(1-radiusPair z) := div_mul_cancel₀ _ a.ne'
  have e : mulY t z * ‖z 1‖ = 1 - mulX t z * (1-‖z 1‖) := by
    unfold mulX mulY
    rcases le_total ‖z 0‖ (1-‖z 1‖) with g|g
    · rw [show radiusPair z = 1-‖z 1‖ from max_eq_right g,
        max_eq_left (show ‖z 1‖ ≤ 1-‖z 0‖ by linarith)]
      field_simp [(sub_pos.mpr l).ne',(sub_pos.mpr m).ne']
      ring
    have nz := (sub_pos.mpr m).trans_le g
    have nw : 0 < ‖z 1‖ := by linarith
    rw [show radiusPair z = ‖z 0‖ from max_eq_left g,
      max_eq_right (show 1-‖z 0‖ ≤ ‖z 1‖ by linarith)]
    field_simp
    ring
  have k : 0 < mulY t z := by
    by_cases zero : ‖z 1‖ = 0
    · have j : radiusPair z = 1 := by simp [radiusPair,zero,max_eq_right l.le]
      have h : mulY t z = t := by
        rw [mulY,j,zero,max_eq_left (sub_nonneg.mpr l.le)]
        field_simp [(sub_pos.mpr l).ne']
        ring
      rwa [h]
    have y := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
    have w : radiusPair z < 1 := max_lt l (by linarith)
    have lt : mulX t z * (1-‖z 1‖) < 1 :=
      (mul_le_mul_of_nonneg_left r u.le).trans_lt (by rw [v]; nlinarith)
    exact pos_of_mul_pos_left (by rw [e]; linarith : 0 < mulY t z * ‖z 1‖) y.le
  have ex : ‖radial t z 0‖ = mulX t z * ‖z 0‖ := by
    simp [radial,norm_smul,Real.norm_of_nonneg u.le]
  have ey : 1-‖radial t z 1‖ = mulX t z * (1-‖z 1‖) := by
    simp [radial,norm_smul,Real.norm_of_nonneg k.le,e]
  have eq : radiusPair (radial t z) = 1-t*(1-radiusPair z) := by
    rw [← v]
    change max ‖radial t z 0‖ (1-‖radial t z 1‖) = _
    rw [ex,ey,← mul_max_of_nonneg _ _ u.le]; rfl
  refine ⟨p013_l32.mpr ?_,eq,ex,ey,k⟩
  intro i
  fin_cases i
  · change ‖radial t z 0‖ < 1
    rw [ex]
    rcases b.eq_or_lt with j|j
    · simpa [mulX,j] using l
    exact (mul_le_mul_of_nonneg_left (show ‖z 0‖ ≤ radiusPair z from le_max_left _ _) u.le).trans_lt (by rw [v]; nlinarith)
  change ‖radial t z 1‖ < 1
  exact sub_pos.mp (by rw [ey]; exact mul_pos u (sub_pos.mpr m))

private lemma radial_inverse {z : Space 2} (h : z ∈ square) {t s : ℝ}
    (p : 0 < t) (a : 0 < s) (b : s*t = 1) (q : 0 < 1-t*(1-radiusPair z)) :
    radial s (radial t z) = z := by
  obtain ⟨m,e,_,l,k⟩ := radial_laws h p q
  have u := (radius_bounds h).1
  have w : 1-s*(1-radiusPair (radial t z)) = radiusPair z := by
    rw [e]; linear_combination (radiusPair z - 1) * b
  have x : mulX s (radial t z) * mulX t z = 1 := by
    unfold mulX
    rw [w,e]
    field_simp
  obtain ⟨_,_,_,g,d⟩ := radial_laws m a (by rw [w]; exact u)
  have n : ‖radial s (radial t z) 1‖ = ‖z 1‖ := by
    rw [l,← mul_assoc,x,one_mul] at g
    linarith
  funext i; fin_cases i
  · change mulX s (radial t z) • mulX t z • z 0 = z 0
    rw [smul_smul,x,one_smul]
  change mulY s (radial t z) • mulY t z • z 1 = z 1
  rw [smul_smul]
  by_cases j : z 1 = 0
  · simp [j]
  change ‖mulY s (radial t z) • mulY t z • z 1‖ = _ at n
  rw [smul_smul,norm_smul,Real.norm_of_nonneg (mul_pos d k).le] at n
  rw [mul_right_cancel₀ (norm_ne_zero_iff.mpr j) (n.trans (one_mul _).symm),one_smul]

theorem exercise_4_4_9_topology : Nonempty (↥square ≃ₜ ↥figure) := by
  have pos {z} (hz : z ∈ square) : 0 < 1-1/2*(1-radiusPair z) := by
    linarith [(radius_bounds hz).1]
  have inv {z} (hz : z ∈ figure) : 0 < 1-2*(1-radiusPair z) := by
    linarith [((figure_iff z).mp hz).2]
  have sub : figure ⊆ square := fun z h => ((figure_iff z).mp h).1
  have f : MapsTo (radial (1/2)) square figure := by
    intro z hz
    obtain ⟨m,e,_⟩ := radial_laws hz (by norm_num) (pos hz)
    exact (figure_iff _).mpr ⟨m,by linarith [(radius_bounds hz).1]⟩
  have g : MapsTo (radial 2) figure square := fun _ h =>
    (radial_laws (sub h) (by norm_num) (inv h)).1
  exact ⟨{
    toFun := fun z => ⟨_,f z.property⟩
    invFun := fun z => ⟨_,g z.property⟩
    left_inv := fun z => Subtype.ext (radial_inverse z.property (by norm_num)
      (by norm_num) (by norm_num) (pos z.property))
    right_inv := fun z => Subtype.ext (radial_inverse (sub z.property) (by norm_num)
      (by norm_num) (by norm_num) (inv z.property))
    continuous_toFun := (continuousOn_iff_continuous_restrict.mp (radial_cont _)).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_restrict.mp
      ((radial_cont _).mono sub)).subtype_mk _ }⟩
abbrev FigureHomeomorphicToBidisc := exercise_4_4_9_topology

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
