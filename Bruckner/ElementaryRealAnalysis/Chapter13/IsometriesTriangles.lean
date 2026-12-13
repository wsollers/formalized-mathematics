import Bruckner.ElementaryRealAnalysis.Chapter13.IsometriesPlane
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! The SSS observation and Figure 13.3. We take the entire closed
triangle, not just the ordered list of its vertices. Coordinates for the
figure use one unit for the short leg, with the first right angle at zero. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Set Submodule
open scoped RealInnerProductSpace

abbrev closedTriangle13 (a b c : Rn 2) : Set (Rn 2) := convexHull ℝ {a, b, c}

private theorem triangleImage (e : Rn 2 ≃ᵢ Rn 2) (a b c : Rn 2) :
    e '' closedTriangle13 a b c = closedTriangle13 (e a) (e b) (e c) := by
  have h : e '' convexHull ℝ {a, b, c} = convexHull ℝ (e '' {a, b, c}) :=
    e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _
  simpa only [closedTriangle13, image_insert_eq, image_singleton] using h

-- Align two vectors by one reflection, then fix the first vector
-- while reflecting the second into place.
private theorem alignPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y x' y' : E) (hx : ‖x‖ = ‖x'‖) (hy : ‖y‖ = ‖y'‖)
    (hd : ‖x - y‖ = ‖x' - y'‖) :
    ∃ e : E ≃ₗᵢ[ℝ] E, e x = x' ∧ e y = y' := by
  let r := Submodule.reflection (ℝ ∙ (x - x'))ᗮ
  have hr : r x = x' := Submodule.reflection_sub hx
  have hnorm : ‖r y‖ = ‖y'‖ := (r.norm_map y).trans hy
  have hdist : ‖x' - r y‖ = ‖x' - y'‖ := by
    calc
      _ = ‖r (x - y)‖ := by rw [map_sub, hr]
      _ = _ := (r.norm_map _).trans hd
  have ho : x' ∈ (ℝ ∙ (r y - y'))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
    have h := congrArg (fun z : ℝ => z ^ 2) hdist
    simp only [norm_sub_sq_real, hnorm] at h
    linarith
  let s := Submodule.reflection (ℝ ∙ (r y - y'))ᗮ
  refine ⟨r.trans s, ?_, Submodule.reflection_sub hnorm⟩
  change s (r x) = x'
  rw [hr]
  exact Submodule.reflection_mem_subspace_eq_self ho

theorem p865_l08 {a b c a' b' c' : Rn 2}
    (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c') (hca : dist c a = dist c' a') :
    ∃ e : Rn 2 ≃ᵢ Rn 2, e a = a' ∧ e b = b' ∧ e c = c' ∧
      e '' closedTriangle13 a b c = closedTriangle13 a' b' c' := by
  rw [dist_comm, dist_comm a' b', dist_eq_norm, dist_eq_norm] at hab
  rw [dist_eq_norm, dist_eq_norm] at hca hbc
  obtain ⟨r, hr, hs⟩ := alignPair (b - a) (c - a) (b' - a') (c' - a') hab hca
    (by simpa only [sub_sub_sub_cancel_right] using hbc)
  let e := ((IsometryEquiv.subRight a).trans r.toIsometryEquiv).trans (IsometryEquiv.addRight a')
  have ha : e a = a' := by
    change r (a - a) + a' = a'
    simp
  have hb : e b = b' := by
    change r (b - a) + a' = b'
    rw [hr, sub_add_cancel]
  have hc : e c = c' := by
    change r (c - a) + a' = c'
    rw [hs, sub_add_cancel]
  exact ⟨e, ha, hb, hc, by rw [triangleImage, ha, hb, hc]⟩

abbrev EqualSideLengthsGiveAnAmbientRigidMotion := @p865_l08

private def restrictPlaneIsometry {S T : Set (Rn 2)} (e : Rn 2 ≃ᵢ Rn 2) (h : e '' S = T) :
    S ≃ᵢ T :=
  IsometryEquiv.mk' (fun x => ⟨e x.val, h ▸ mem_image_of_mem e x.property⟩)
    (fun y => ⟨e.symm y.val, by
      have hy : y.val ∈ e '' S := by rw [h]; exact y.property
      obtain ⟨x, hx, he⟩ := hy
      rwa [← he, e.symm_apply_apply]⟩)
    (fun y => Subtype.ext (e.apply_symm_apply _)) (fun x y => e.isometry x.val y.val)

theorem p865_l18 {a b c a' b' c' : Rn 2}
    (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c') (hca : dist c a = dist c' a') :
    Nonempty (closedTriangle13 a b c ≃ᵢ closedTriangle13 a' b' c') := by
  obtain ⟨e, _, _, _, h⟩ := p865_l08 hab hbc hca
  exact ⟨restrictPlaneIsometry e h⟩

abbrev CongruentTrianglesAreIsometricSubspaces := @p865_l18

abbrev figureFirst := closedTriangle13 (planePoint 0 0) (planePoint 2 0) (planePoint 0 1)
abbrev figureSecond := closedTriangle13 (planePoint 3 2) (planePoint 3 0) (planePoint 4 2)
abbrev figureThird := closedTriangle13 (planePoint 6 0) (planePoint 4 0) (planePoint 6 1)

def turn13 (c s : ℝ) (x : Rn 2) : Rn 2 :=
  planePoint (c * x 0 - s * x 1) (s * x 0 + c * x 1)

inductive DirectMotion13 : (Rn 2 → Rn 2) → Prop where
  | translate (v : Rn 2) : DirectMotion13 (fun x => x + v)
  | rotate (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : DirectMotion13 (turn13 c s)
  | comp {f g} : DirectMotion13 f → DirectMotion13 g → DirectMotion13 (f ∘ g)

private def twiceArea (x y z : Rn 2) :=
  (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

private theorem directInvariants {f} (h : DirectMotion13 f) :
    Isometry f ∧ ∀ x y z, twiceArea (f x) (f y) (f z) = twiceArea x y z := by
  induction h with
  | translate v =>
    refine ⟨(IsometryEquiv.addRight v).isometry, fun x y z => ?_⟩
    simp only [twiceArea, PiLp.add_apply, add_sub_add_right_eq_sub]
  | rotate c s h =>
    constructor
    · apply isometry_iff_dist_eq.mpr
      intro x y
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      calc
        _ = (c ^ 2 + s ^ 2) * dist x y ^ 2 := by
          simp only [turn13, planeDistanceSquared, planePoint_zero, planePoint_one]
          ring
        _ = _ := by rw [h, one_mul]
    · intro x y z
      calc
        _ = (c ^ 2 + s ^ 2) * twiceArea x y z := by
          simp only [turn13, twiceArea, planePoint_zero, planePoint_one]
          ring
        _ = _ := by rw [h, one_mul]
  | comp _ _ ih ig =>
    exact ⟨ih.1.comp ig.1, fun x y z => (ih.2 _ _ _).trans (ig.2 x y z)⟩

private theorem point13_ext {u v : Rn 2} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem p865_l20 :
    ∃ e : Rn 2 ≃ᵢ Rn 2, ⇑e = turn13 0 (-1) ∘ (fun x => x + planePoint (-2) 3) ∧
      DirectMotion13 e ∧ e '' figureFirst = figureSecond := by
  let f := turn13 0 (-1) ∘ (fun x => x + planePoint (-2) 3)
  have hm : DirectMotion13 f :=
    .comp (.rotate 0 (-1) (by norm_num)) (.translate (planePoint (-2) 3))
  have hs : Function.Surjective f := by
    intro y
    refine ⟨planePoint (2 - y 1) (y 0 - 3), ?_⟩
    apply point13_ext <;> simp [f, turn13, PiLp.add_apply] <;> ring
  obtain ⟨e, he⟩ := (definition_13_40_iff f).mpr ⟨hs, (directInvariants hm).1.dist_eq⟩
  refine ⟨e, he, by rw [he]; exact hm, ?_⟩
  have h (x y : ℝ) : e (planePoint x y) = planePoint (y + 3) (2 - x) := by
    rw [he]
    apply point13_ext <;> simp [f, turn13, PiLp.add_apply] <;> ring
  unfold figureFirst figureSecond
  rw [triangleImage, h, h, h]
  norm_num

abbrev TranslateThenTurnClockwiseToTheSecondTriangle := p865_l20

private theorem thirdBounds {p : Rn 2} (hp : p ∈ figureThird) :
    4 + 2 * p 1 ≤ p 0 ∧ p 0 ≤ 6 ∧ 0 ≤ p 1 := by
  let T := {x : Rn 2 | 4 + 2 * x 1 ≤ x 0 ∧ x 0 ≤ 6 ∧ 0 ≤ x 1}
  have hc : Convex ℝ T := by
    rintro x ⟨hx, hx', hx''⟩ y ⟨hy, hy', hy''⟩ a b ha hb hab
    simp only [T, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb],
      by nlinarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb],
      add_nonneg (mul_nonneg ha hx'') (mul_nonneg hb hy'')⟩
  have hi : {planePoint 6 0, planePoint 4 0, planePoint 6 1} ⊆ T := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num [T]
  exact convexHull_min hi hc hp

-- Only the two endpoints of the hypotenuse realize the full diagonal
-- of the bounding rectangle, in either order.
private theorem endpointsThird {b c : Rn 2} (hb : b ∈ figureThird) (hc : c ∈ figureThird)
    (h : dist b c ^ 2 = 5) :
    (b = planePoint 4 0 ∧ c = planePoint 6 1) ∨
    (b = planePoint 6 1 ∧ c = planePoint 4 0) := by
  obtain ⟨hb₀, hb₁, hb₂⟩ := thirdBounds hb
  obtain ⟨hc₀, hc₁, hc₂⟩ := thirdBounds hc
  rw [planeDistanceSquared] at h
  have hx : (b 0 - c 0) ^ 2 ≤ 2 ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 + (b 0 - c 0) by linarith)
      (show 0 ≤ 2 - (b 0 - c 0) by linarith)]
  have hy : (b 1 - c 1) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + (b 1 - c 1) by linarith)
      (show 0 ≤ 1 - (b 1 - c 1) by linarith)]
  have hx' : (b 0 - c 0) ^ 2 = 2 ^ 2 := by linarith
  have hy' : (b 1 - c 1) ^ 2 = 1 ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx' with ex | ex
  · right
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy' with ey | ey
    · constructor <;> apply point13_ext <;> simp only [planePoint_zero, planePoint_one] <;> linarith
    · linarith
  · left
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy' with ey | ey
    · linarith
    · constructor <;> apply point13_ext <;> simp only [planePoint_zero, planePoint_one] <;> linarith

theorem p865_l21 :
    ¬ ∃ f : Rn 2 → Rn 2, DirectMotion13 f ∧ f '' figureFirst = figureThird := by
  rintro ⟨f, hf, him⟩
  obtain ⟨hi, ho⟩ := directInvariants hf
  have mem (x) (hx : x ∈ ({planePoint 0 0, planePoint 2 0, planePoint 0 1} : Set (Rn 2))) :
      f x ∈ figureThird := by
    rw [← him]
    exact mem_image_of_mem f (subset_convexHull ℝ _ hx)
  have ha := thirdBounds (mem (planePoint 0 0) (by simp))
  have hbc : dist (f (planePoint 2 0)) (f (planePoint 0 1)) ^ 2 = 5 := by
    rw [hi.dist_eq]
    norm_num [planeDistanceSquared]
  have harea := ho (planePoint 0 0) (planePoint 2 0) (planePoint 0 1)
  rcases endpointsThird (mem (planePoint 2 0) (by simp))
      (mem (planePoint 0 1) (by simp)) hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · simp only [hb, hc, twiceArea, planePoint_zero, planePoint_one] at harea
    nlinarith [ha.1]
  · simp only [hb, hc, twiceArea, planePoint_zero, planePoint_one] at harea
    have hx : f (planePoint 0 0) 0 = 6 := by nlinarith [ha.2.1, ha.2.2]
    have hy : f (planePoint 0 0) 1 = 0 := by nlinarith
    have hd := congrArg (fun t : ℝ => t ^ 2) (hi.dist_eq (planePoint 0 0) (planePoint 0 1))
    norm_num [hc, planeDistanceSquared, hx, hy] at hd

abbrev NoPlanarTranslationRotationCombinationReachesTheMirrorTriangle := p865_l21

def mirror13 (x : Rn 2) : Rn 2 := planePoint (6 - x 0) (x 1)

theorem p865_l23 :
    ∃ e : figureFirst ≃ᵢ figureThird, ∀ x, (e x).val = mirror13 x.val := by
  have inv (x : Rn 2) : mirror13 (mirror13 x) = x := by
    apply point13_ext <;> simp [mirror13]
  have hi : Isometry mirror13 := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [planeDistanceSquared, mirror13, planePoint_zero, planePoint_one]
    ring
  let e := IsometryEquiv.mk' mirror13 mirror13 inv hi
  have he : e '' figureFirst = figureThird := by
    unfold figureFirst figureThird
    rw [triangleImage]
    change closedTriangle13 (mirror13 (planePoint 0 0)) (mirror13 (planePoint 2 0))
      (mirror13 (planePoint 0 1)) = _
    norm_num [mirror13]
  exact ⟨restrictPlaneIsometry e he, fun _ => rfl⟩

abbrev ReflectTheFirstTriangleOntoTheThird := p865_l23

def liftToSpace13 (x : Rn 2) : Rn 3 := !₂[x 0, x 1, 0]

theorem p865_l24 :
    ∃ e : Rn 3 ≃ᵢ Rn 3, (∀ x, e x = !₂[6 - x 0, x 1, -x 2]) ∧
      e '' (liftToSpace13 '' figureFirst) = liftToSpace13 '' figureThird := by
  let f : Rn 3 → Rn 3 := fun x => !₂[6 - x 0, x 1, -x 2]
  have inv (x : Rn 3) : f (f x) = x := by
    ext i
    fin_cases i <;> simp [f, PiLp.toLp_apply]
  have hi : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    change (6 - x 0 - (6 - y 0)) ^ 2 + (x 1 - y 1) ^ 2 + (-x 2 - -y 2) ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2
    ring
  refine ⟨IsometryEquiv.mk' f f inv hi, fun _ => rfl, ?_⟩
  obtain ⟨e, he⟩ := p865_l23
  have hl (x : figureFirst) : f (liftToSpace13 x.val) = liftToSpace13 (e x).val := by
    rw [he]
    ext i
    fin_cases i <;> simp [liftToSpace13, f, mirror13, PiLp.toLp_apply]
  change f '' (liftToSpace13 '' figureFirst) = _
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, (e ⟨x, hx⟩).property, (hl ⟨x, hx⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    exact ⟨_, ⟨z.val, z.property, rfl⟩, by rw [hl z, hz]⟩

abbrev HalfTurnInSpaceCarriesTheLiftedTrianglesOntoEachOther := p865_l24

theorem figure_13_3 : Nonempty (figureFirst ≃ᵢ figureSecond) ∧
    Nonempty (figureFirst ≃ᵢ figureThird) ∧ Nonempty (figureSecond ≃ᵢ figureThird) := by
  obtain ⟨e, _, _, he⟩ := p865_l20
  obtain ⟨g, _⟩ := p865_l23
  let h := restrictPlaneIsometry e he
  exact ⟨⟨h⟩, ⟨g⟩, ⟨h.symm.trans g⟩⟩

abbrev AllThreeTrianglesInTheFigureAreIsometric := figure_13_3

end Bruckner.ElementaryRealAnalysis.Chapter13
