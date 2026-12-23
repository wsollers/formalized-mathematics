import Kinsey.TopologyOfSurfaces.Chapter11.Sectors

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02
noncomputable section

theorem exercise_11_16_2 :
    (∀ x y : ℝ, tiltedRim (x,y) ≤ tiltedRim (3,0) ∧
      (tiltedRim (x,y) = tiltedRim (3,0) ↔ x = 3 ∧ y = 0)) ∧
    (∀ x y : ℝ, |x+1| < 1/4 → |y| < 1/4 → x ≠ -1 ∨ y ≠ 0 →
      tiltedRim (-1,0) < tiltedRim (x,y)) ∧
    (∀ t : ℝ, 0 < |t| → |t| < 1/4 →
      tiltedRim (-2+t,0) < tiltedRim (-2,0) ∧ tiltedRim (-2,0) < tiltedRim (-2,t)) ∧
    (∀ a : ℝ, Critical (LevelField tiltedRim) (a,0) → 0 < tiltedRim (a,0)) := by
  refine ⟨fun x y => ?_,fun x y hx hy hn => ?_,fun t ht hu => ?_,fun a ha => ?_⟩
  · have e : tiltedRim (3,0) - tiltedRim (x,y) =
        (x^2+y^2-9)^2 + 4*(x-3)^2 + 4*y^2 := by unfold tiltedRim; ring
    refine ⟨by nlinarith [sq_nonneg (x^2+y^2-9),sq_nonneg (x-3),sq_nonneg y],?_⟩
    constructor
    · intro h; constructor <;>
        nlinarith [sq_nonneg (x^2+y^2-9),sq_nonneg (x-3),sq_nonneg y]
    · rintro ⟨rfl,rfl⟩; rfl
  · have e : tiltedRim (x,y) - tiltedRim (-1,0) =
        (x+1)^2*(12-(x-1)^2) + y^2*(14-2*x^2-y^2) := by unfold tiltedRim; ring
    have h₁ : 0 < 12-(x-1)^2 := by
      nlinarith [sq_lt_sq.mpr (show |x+1| < |(1/4:ℝ)| by simpa using hx), (abs_lt.mp hx).1]
    have h₂ : 0 < 14-2*x^2-y^2 := by
      nlinarith [sq_lt_sq.mpr (show |x+1| < |(1/4:ℝ)| by simpa using hx),
        (abs_lt.mp hx).1,sq_lt_sq.mpr (show |y| < |(1/4:ℝ)| by simpa using hy)]
    rw [← sub_pos,e]
    rcases hn with hn|hn
    · have shiftedNe : x+1 ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hn
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero shiftedNe) h₁)
        (mul_nonneg (sq_nonneg _) h₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h₁.le)
        (mul_pos (sq_pos_of_ne_zero hn) h₂)
  · have hp := sq_pos_of_ne_zero (abs_pos.mp ht)
    have hl : t^2 < (1/4:ℝ)^2 := sq_lt_sq.mpr (by simpa using hu)
    unfold tiltedRim
    constructor
    · nlinarith [mul_pos hp (show 0 < (t-4)^2-6 by nlinarith [(abs_lt.mp hu).2])]
    · nlinarith [mul_pos hp (show 0 < 6-t^2 by linarith)]
  · rw [exercise_11_16_2_critical] at ha
    rcases ha.1 with rfl|rfl|rfl <;> norm_num [tiltedRim]
abbrev TiltedCraterLandmarks := exercise_11_16_2

/-- Reflect the right-hand half in the vertical axis. The patch rejoins
the round cap with a double zero of the correction at radius one. -/
def hollow (u y : ℝ) :=
  5 - (1+u)^2 - y^2 - 50/9*(1-u^2-y^2)^2

def twinLake (x y : ℝ) :=
  if (|x|-1)^2+y^2 ≤ 1 then hollow (|x|-1) y else 5-x^2-y^2

lemma hollowWet {u y : ℝ} (hr : u^2+y^2 ≤ 1) (hw : hollow u y ≤ 0) :
    u^2+y^2 < 9/25 := by
  by_contra! h
  unfold hollow at hw
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h),
    sq_nonneg (u-3/5), sq_nonneg y]

lemma hollowStar {u y : ℝ} (hr : u^2+y^2 ≤ 1) (hw : hollow u y ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : hollow (t*u) (t*y) < 0 := by
  let z := u^2+y^2
  have hz : z < 9/25 := hollowWet hr hw
  have hb : 0 ≤ 91-50*(1+t+t^2)*z := by
    nlinarith [mul_nonneg (show 0 ≤ 3-(1+t+t^2) by nlinarith)
      (show 0 ≤ z by unfold z; positivity)]
  have e : hollow (t*u) (t*y) = t*hollow u y + (1-t)*hollow 0 0 -
      t*(1-t)*z*(91-50*(1+t+t^2)*z)/9 := by unfold z hollow; ring
  rw [e]
  have ht' := sub_pos.mpr hu
  have hz' : 0 ≤ z := by unfold z; positivity
  exact sub_neg.mpr (lt_of_lt_of_le (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht hw)
    (mul_neg_of_pos_of_neg ht' (by norm_num [hollow]))) (by positivity))

lemma hollowStationary (u y : ℝ) (hr : u^2+y^2 < 1) :
    (deriv (fun s => hollow s y) u = 0 ∧ deriv (hollow u) y = 0) ↔
    (u = 1/10 ∨ u = 9/10) ∧ y = 0 := by
  have hx : HasDerivAt (fun s => hollow s y)
      (-2*(1+u)+200/9*u*(1-u^2-y^2)) u := by
    have h := hasDerivAt_id' u
    exact (((((h.const_add 1).pow 2).const_sub 5).sub_const (y^2)).sub
      (((((h.pow 2).const_sub 1).sub_const (y^2)).pow 2).const_mul (50/9))).congr_deriv
      (by simp only [Pi.pow_apply]; ring)
  have hy : HasDerivAt (hollow u) (y*(-2+200/9*(1-u^2-y^2))) y := by
    have h := (hasDerivAt_id' y).pow 2
    exact ((h.const_sub (5-(1+u)^2)).sub
      (((h.const_sub (1-u^2)).pow 2).const_mul (50/9))).congr_deriv
      (by simp only [Pi.pow_apply]; ring)
  rw [hx.deriv,hy.deriv]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h : y = 0 := (mul_eq_zero.mp h₂).resolve_right (fun he => by
      linarith [congrArg (fun s => u*s) he])
    subst y
    have e : (u+1)*((u-1/10)*(u-9/10)) = 0 := by linarith
    rcases mul_eq_zero.mp e with h|h
    · exfalso; nlinarith
    · exact ⟨by simpa [mul_eq_zero,sub_eq_zero] using h,rfl⟩
  · rintro ⟨rfl|rfl,rfl⟩ <;> norm_num

theorem exercise_11_18 :
    (∀ x y, twinLake (-x) y = twinLake x y) ∧
    (∀ x y, 1 < (|x|-1)^2+y^2 → twinLake x y = 5-x^2-y^2) ∧
    (∀ u y, u^2+y^2 ≤ 1 → hollow u y ≤ 0 →
      u^2+y^2 < 9/25 ∧ ∀ t, 0 ≤ t → t < 1 → hollow (t*u) (t*y) < 0) ∧
    hollow 0 0 < 0 ∧
    (∀ u y, u^2+y^2 < 1 → 0 < hollow u y →
      ((deriv (fun s => hollow s y) u = 0 ∧ deriv (hollow u) y = 0) ↔
        u = 9/10 ∧ y = 0)) ∧
    (∀ t : ℝ, 0 < |t| → |t| < 1/10 →
      hollow (9/10+t) 0 < hollow (9/10) 0 ∧ 0 < hollow (9/10) 0 ∧
      hollow (9/10) 0 < hollow (9/10) t) ∧
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → twinLake x y < twinLake 0 0) := by
  refine ⟨by intros; simp [twinLake],fun x y h => if_neg h.not_ge,
    fun u y hr hw => ⟨hollowWet hr hw,fun _ ht hu => hollowStar hr hw ht hu⟩,
    by norm_num [hollow],fun u y hr hp => ?_,fun t ht hu => ?_,fun x y hn => ?_⟩
  · rw [hollowStationary u y hr]
    constructor
    · rintro ⟨rfl|rfl,rfl⟩
      · norm_num [hollow] at hp
      · exact ⟨rfl,rfl⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  · have h := sq_pos_of_ne_zero (abs_pos.mp ht)
    have e : t^2 < (1/10:ℝ)^2 := sq_lt_sq.mpr (by simpa using hu)
    unfold hollow
    refine ⟨?_,by norm_num,?_⟩
    · nlinarith [mul_pos h (show 0 < 50*t^2+180*t+152 by nlinarith [(abs_lt.mp hu).1])]
    · nlinarith [mul_pos h (show 0 < 10-50*t^2 by linarith)]
  · have h : 0 < x^2+y^2 := by
      rcases hn with hn|hn
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
    norm_num [twinLake,hollow]
    split <;> nlinarith [sq_abs x,sq_nonneg (1-(|x|-1)^2-y^2)]
abbrev TwoLakeContourMap := exercise_11_18

end
end Kinsey.TopologyOfSurfaces.Chapter11
