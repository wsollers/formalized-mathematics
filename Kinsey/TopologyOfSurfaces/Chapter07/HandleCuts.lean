import Kinsey.TopologyOfSurfaces.Chapter07.GenusTwoCovers
import Kinsey.TopologyOfSurfaces.Chapter07.Seams
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Convex

/-! The two-handled torus cut open along both handles. In the eight-sided polygon of the surface
a chord joining the midpoints of the two sides of a handle that carry the same label closes up to
a circle. The two chords are the cuts of Example 7.20; the drawings with two, four and five sheets
are then coverings by tori with three, five and six handles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter03 Chapter04 Chapter04.Words Chapter05 Function Set Topology
noncomputable section
namespace HandleCuts

private abbrev Sheet := Chapter01.Disc
abbrev Genus2 := Pasted [HandleWord 2]

/-- The distance of the chords from the center. -/
def r : ℝ := √2/2

lemma r_sq : r^2 = 1/2 := by rw [r,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
lemma r_low : (7:ℝ)/10 < r := by
  have : 0 ≤ r := by unfold r; positivity
  nlinarith [r_sq]
lemma r_high : r < (71:ℝ)/100 := by
  have : 0 ≤ r := by unfold r; positivity
  nlinarith [r_sq]

def dir (v : Bool) : Circle := Circle.exp (-(3*Real.pi/8 + if v then Real.pi else 0))

/-- The polygon turned so that the chord of the handle `v` stands upright on the right. -/
def spin (v : Bool) (z : Sheet) : ℂ := z.val * dir v

lemma spin_cont (v : Bool) : Continuous (spin v) := by unfold spin; fun_prop

lemma spin_norm (v : Bool) (z : Sheet) : ‖spin v z‖ ≤ 1 := by
  rw [spin,norm_mul,Circle.norm_coe,mul_one]
  exact mem_closedBall_zero_iff.mp z.2

def pt (v : Bool) (w : ℂ) (h : ‖w‖ ≤ 1) : Sheet :=
  ⟨w * ((dir v)⁻¹ : Circle),by
    rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,mul_one]; exact h⟩

lemma spin_pt (v : Bool) (w : ℂ) (h : ‖w‖ ≤ 1) : spin v (pt v w h) = w := by
  change w * ((dir v)⁻¹ : Circle) * (dir v : ℂ) = w
  rw [mul_assoc,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,mul_one]

lemma pt_spin (v : Bool) (z : Sheet) : pt v (spin v z) (spin_norm v z) = z := by
  refine Subtype.ext ?_
  change z.val * (dir v : ℂ) * ((dir v)⁻¹ : Circle) = z.val
  rw [mul_assoc,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,mul_one]

lemma dir_true : ((dir true : Circle) : ℂ) = -(dir false : Circle) := by
  have : dir true = dir false * Circle.exp (-Real.pi) := by
    rw [dir,dir,← Circle.exp_add]; congr 1; simp; ring
  rw [this,Circle.coe_mul,Circle.coe_exp]
  have : Complex.exp ((-Real.pi : ℝ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]; norm_num
  rw [this]; ring

lemma spin_true (z : Sheet) : spin true z = -spin false z := by
  rw [spin,spin,dir_true]; ring

lemma spin_not (v : Bool) (z : Sheet) : spin (!v) z = -spin v z := by
  cases v
  · exact spin_true z
  · change spin false z = _
    rw [spin_true,neg_neg]

def turned (v : Bool) (x : ℝ) : ℝ := 2*Real.pi*(x/8) - (3*Real.pi/8 + if v then Real.pi else 0)

lemma spin_side (v : Bool) (i : ℕ) (t : unitInterval) :
    spin v (Words.side 8 i t) = (Circle.exp (turned v (i+t)) : Circle) := by
  have : Circle.exp (turned v (i+t)) = Circle.exp (2*Real.pi*((i+t)/8)) * dir v := by
    rw [dir,← Circle.exp_add,turned,sub_eq_add_neg]
  rw [this,Circle.coe_mul]
  rfl

lemma exp_re (x : ℝ) : ((Circle.exp x : Circle) : ℂ).re = Real.cos x := by
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]

lemma cos_low {x : ℝ} (h : |x-Real.pi| ≤ 5*Real.pi/8) : Real.cos x ≤ r - 1/8 := by
  have p := Real.pi_pos
  have a : Real.cos (5*Real.pi/8) ≤ Real.cos |x-Real.pi| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
  rw [Real.cos_abs,Real.cos_sub_pi] at a
  have b : Real.cos (5*Real.pi/8) = -Real.sin (Real.pi/8) := by
    rw [show 5*Real.pi/8 = Real.pi/8 + Real.pi/2 by ring,Real.cos_add_pi_div_two]
  have c : Real.sin (Real.pi/8) < Real.pi/8 := Real.sin_lt (by positivity)
  have := Real.pi_lt_d2
  linarith [r_low]

lemma cos_low' {x : ℝ} (h : |x+Real.pi| ≤ 5*Real.pi/8) : Real.cos x ≤ r - 1/8 := by
  rw [← Real.cos_neg]
  refine cos_low ?_
  rwa [show -x-Real.pi = -(x+Real.pi) by ring,abs_neg]

lemma cos_high {x : ℝ} (h : |x| ≤ Real.pi/8) : r + 1/8 ≤ Real.cos x := by
  have a := Real.one_sub_sq_div_two_le_cos (x := x)
  have b : x^2 ≤ (2/5:ℝ)^2 := by
    rw [← sq_abs]
    have := Real.pi_lt_d2
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  linarith [r_high]

/-- Across each seam the turned polygon is either reflected or far from the chord. -/
lemma seam_facts (v : Bool) {c : ℕ} (hc : c < 2*2) (t : unitInterval) :
    spin v (Words.side 8 (4*(c/2)+c%2+2) (toward false t)) =
        (starRingEnd ℂ) (spin v (Words.side 8 (4*(c/2)+c%2) t)) ∨
      (1/8 ≤ |(spin v (Words.side 8 (4*(c/2)+c%2) t)).re - r| ∧
        1/8 ≤ |(spin v (Words.side 8 (4*(c/2)+c%2+2) (toward false t))).re - r|) := by
  have h0 := t.2.1
  have h1 := t.2.2
  have p := Real.pi_pos
  have q0 : 0 ≤ Real.pi*t.val := by positivity
  have q1 : Real.pi*t.val ≤ Real.pi := by nlinarith
  have hs : (toward false t).val = 1 - t.val := rfl
  have far {y : ℝ} (h : y ≤ r - 1/8 ∨ r + 1/8 ≤ y) : 1/8 ≤ |y-r| := by
    rcases h with h | h
    · rw [abs_sub_comm]; exact (by linarith : (1:ℝ)/8 ≤ r-y).trans (le_abs_self _)
    · exact (by linarith : (1:ℝ)/8 ≤ y-r).trans (le_abs_self _)
  have mirror {x y : ℝ} (h : y = -x) : ((Circle.exp y : Circle) : ℂ) =
      (starRingEnd ℂ) (Circle.exp x : Circle) := by
    rw [h,Circle.exp_neg,Circle.coe_inv_eq_conj]
  simp only [spin_side,exp_re,hs]
  have low {x : ℝ} (h : |x-Real.pi| ≤ 5*Real.pi/8 ∨ |x+Real.pi| ≤ 5*Real.pi/8) :=
    far (.inl (h.elim cos_low cos_low'))
  have high {x : ℝ} (h : |x| ≤ Real.pi/8) := far (.inr (cos_high h))
  interval_cases c <;> cases v <;> simp only [turned,Bool.false_eq_true,if_true,if_false]
  · exact .inl (mirror (by norm_num; ring))
  · norm_num; exact .inr ⟨low (.inr (abs_le.mpr ⟨by linarith,by linarith⟩)),
      low (.inr (abs_le.mpr ⟨by linarith,by linarith⟩))⟩
  · norm_num; exact .inr ⟨high (abs_le.mpr ⟨by linarith,by linarith⟩),
      low (.inl (abs_le.mpr ⟨by linarith,by linarith⟩))⟩
  · norm_num; exact .inr ⟨low (.inr (abs_le.mpr ⟨by linarith,by linarith⟩)),
      low (.inr (abs_le.mpr ⟨by linarith,by linarith⟩))⟩
  · norm_num; exact .inr ⟨low (.inl (abs_le.mpr ⟨by linarith,by linarith⟩)),
      low (.inl (abs_le.mpr ⟨by linarith,by linarith⟩))⟩
  · exact .inl (mirror (by norm_num; ring))
  · norm_num; exact .inr ⟨low (.inl (abs_le.mpr ⟨by linarith,by linarith⟩)),
      low (.inl (abs_le.mpr ⟨by linarith,by linarith⟩))⟩
  · norm_num; exact .inr ⟨high (abs_le.mpr ⟨by linarith,by linarith⟩),
      low (.inl (abs_le.mpr ⟨by linarith,by linarith⟩))⟩

/-- A function of the turned polygon that is constant away from the chord and even on the unit
circle is a function on the surface. -/
lemma descends {Z : Type*} [TopologicalSpace Z] (v : Bool) {g : ℂ → Z} (hg : Continuous g) (z₀ : Z)
    (even : ∀ w : ℂ, ‖w‖ = 1 → g ((starRingEnd ℂ) w) = g w)
    (flat : ∀ w : ℂ, 1/8 ≤ |w.re-r| → g w = z₀) :
    ∃ f : C(Genus2,Z), ∀ z, f (Words.tile [HandleWord 2] 0 z) = g (spin v z) := by
  refine (handle_seams 2).descend ⟨fun z => g (spin v z),hg.comp (spin_cont v)⟩ fun c hc t => ?_
  have len : (HandleWord 2).length = 8 := handle_length 2
  rw [len]
  change g (spin v _) = g (spin v _)
  rcases seam_facts v hc t with h | ⟨h,k⟩
  · rw [h]
    refine even _ ?_
    rw [spin_side]; exact Circle.norm_coe _
  · rw [flat _ h,flat _ k]

def bump (x : ℝ) : ℝ := max 0 (1-8*|x-r|)
lemma bump_cont : Continuous bump := by unfold bump; fun_prop
lemma bump_nonneg (x : ℝ) : 0 ≤ bump x := le_max_left _ _
lemma bump_far {x : ℝ} (h : 1/8 ≤ |x-r|) : bump x = 0 := max_eq_left (by linarith)
lemma bump_r : bump r = 1 := by simp [bump]
lemma bump_one {x : ℝ} : bump x = 1 ↔ x = r := by
  refine ⟨fun h => ?_,fun h => h ▸ bump_r⟩
  rcases max_choice 0 (1-8*|x-r|) with e | e
  · rw [bump,e] at h; norm_num at h
  · rw [bump,e] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
lemma bump_half {x : ℝ} : 1/2 < bump x ↔ |x-r| < 1/16 := by
  rw [bump,lt_max_iff]
  constructor
  · rintro (h | h)
    · norm_num at h
    · linarith
  · intro h; exact .inr (by linarith)
lemma bump_neg {x : ℝ} (h : bump x ≠ 0) : bump (-x) = 0 := by
  refine bump_far ?_
  have a : |x-r| < 1/8 := by by_contra k; exact h (bump_far (not_lt.mp k))
  have := abs_lt.mp a
  rw [abs_sub_comm]
  exact (by linarith [r_low] : (1:ℝ)/8 ≤ r - -x).trans (le_abs_self _)

/-- Near the chord the height turns once around the circle. -/
def wheelAt (w : ℂ) : ℂ :=
  (bump w.re : ℂ) * Complex.exp ((Real.pi*(w.im/√(max (1-w.re^2) (1/4))) : ℝ) * Complex.I)

lemma wheelAt_cont : Continuous wheelAt := by
  unfold wheelAt
  have a : Continuous fun w : ℂ => √(max (1-w.re^2) (1/4)) := by fun_prop
  have b : ∀ w : ℂ, √(max (1-w.re^2) (1/4)) ≠ 0 := fun w =>
    (Real.sqrt_pos.mpr (lt_max_of_lt_right (by norm_num))).ne'
  have c : Continuous fun w : ℂ => w.im/√(max (1-w.re^2) (1/4)) := Complex.continuous_im.div a b
  have d := bump_cont
  fun_prop

lemma wheelAt_norm (w : ℂ) : ‖wheelAt w‖ = bump w.re := by
  rw [wheelAt,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (bump_nonneg _)]

lemma wheelAt_even (w : ℂ) (h : ‖w‖ = 1) : wheelAt ((starRingEnd ℂ) w) = wheelAt w := by
  rw [wheelAt,wheelAt,Complex.conj_re,Complex.conj_im]
  by_cases hb : bump w.re = 0
  · simp [hb]
  have near : |w.re-r| < 1/8 := by by_contra k; exact hb (bump_far (not_lt.mp k))
  have n := abs_lt.mp near
  have sq : w.re^2 + w.im^2 = 1 := by
    have := Complex.sq_norm w
    rw [h,Complex.normSq_apply] at this
    nlinarith
  have big : 1/4 ≤ 1-w.re^2 := by nlinarith [r_low,r_high]
  rw [max_eq_left big,show 1-w.re^2 = w.im^2 by linarith,Real.sqrt_sq_eq_abs]
  have ne : w.im ≠ 0 := by rintro e; rw [e] at sq; nlinarith
  congr 1
  have one (x : ℝ) (hx : x = 1 ∨ x = -1) : Complex.exp ((Real.pi*x : ℝ)*Complex.I) = -1 := by
    rcases hx with rfl | rfl
    · rw [mul_one,Complex.exp_pi_mul_I]
    · rw [mul_neg_one,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]; norm_num
  rcases lt_or_gt_of_ne ne with k | k
  · rw [abs_of_neg k,one _ (.inl (by field_simp)),one _ (.inr (by field_simp))]
  · rw [abs_of_pos k,one _ (.inr (by field_simp)),one _ (.inl (by field_simp))]

lemma exists_wheel (v : Bool) : ∃ f : C(Genus2,ℂ), ∀ z,
    f (Words.tile [HandleWord 2] 0 z) = wheelAt (spin v z) :=
  descends v wheelAt_cont 0 wheelAt_even fun w h => by rw [wheelAt,bump_far h]; simp

lemma exists_sign (v : Bool) : ∃ f : C(Genus2,ℝ), ∀ z,
    f (Words.tile [HandleWord 2] 0 z) = bump (spin v z).re * ((spin v z).re-r) :=
  descends v (g := fun w => bump w.re * (w.re-r)) (by have := bump_cont; fun_prop) 0
    (fun w _ => by rw [Complex.conj_re]) fun w h => by rw [bump_far h,zero_mul]

def wheel (v : Bool) : C(Genus2,ℂ) := (exists_wheel v).choose
def sign (v : Bool) : C(Genus2,ℝ) := (exists_sign v).choose
lemma wheel_tile (v : Bool) (z : Sheet) :
    wheel v (Words.tile [HandleWord 2] 0 z) = wheelAt (spin v z) := (exists_wheel v).choose_spec z
lemma sign_tile (v : Bool) (z : Sheet) :
    sign v (Words.tile [HandleWord 2] 0 z) = bump (spin v z).re * ((spin v z).re-r) :=
  (exists_sign v).choose_spec z
lemma norm_tile (v : Bool) (z : Sheet) :
    ‖wheel v (Words.tile [HandleWord 2] 0 z)‖ = bump (spin v z).re := by rw [wheel_tile,wheelAt_norm]

/-- The collar of a cut. -/
def collar (v : Bool) : Set Genus2 := {x | 1/2 < ‖wheel v x‖}
lemma collar_open (v : Bool) : IsOpen (collar v) := isOpen_lt continuous_const (by fun_prop)
lemma collar_tile (v : Bool) (z : Sheet) :
    Words.tile [HandleWord 2] 0 z ∈ collar v ↔ |(spin v z).re-r| < 1/16 := by
  rw [collar,mem_setOf_eq,norm_tile,bump_half]

lemma other_zero {v : Bool} {x : Genus2} (h : wheel v x ≠ 0) : wheel (!v) x = 0 := by
  obtain ⟨z,rfl⟩ := tile_onto _ x
  rw [← norm_ne_zero_iff,norm_tile] at h
  rw [← norm_eq_zero,norm_tile,spin_not,Complex.neg_re]
  exact bump_neg h

lemma collar_ne {v : Bool} {x : Genus2} (h : x ∈ collar v) : wheel v x ≠ 0 := by
  rw [← norm_ne_zero_iff]; exact ((by norm_num : (0:ℝ) < 1/2).trans h).ne'

lemma collar_apart {v : Bool} {x : Genus2} (h : x ∈ collar v) : x ∉ collar (!v) := fun k =>
  collar_ne k (other_zero (collar_ne h))

lemma sign_ne {v : Bool} {x : Genus2} (h : x ∈ collar v) (k : ‖wheel v x‖ ≠ 1) : sign v x ≠ 0 := by
  obtain ⟨z,rfl⟩ := tile_onto _ x
  rw [norm_tile] at k
  have n := collar_ne h
  rw [← norm_ne_zero_iff,norm_tile] at n
  rw [sign_tile]
  exact mul_ne_zero n (sub_ne_zero.mpr fun e => k (bump_one.mpr e))

open Classical in
def lipAt (x : Genus2) : Option Bool :=
  if x ∈ collar false then (if 0 < sign false x then some false else none)
  else if 0 < sign true x then some true else none

lemma lip_collar {v : Bool} {x : Genus2} (h : x ∈ collar v) :
    lipAt x = if 0 < sign v x then some v else none := by
  cases v
  · rw [lipAt,if_pos h]
  · have k := collar_apart h
    rw [Bool.not_true] at k
    rw [lipAt,if_neg k]

/-- The two-handled torus with a cut across each of its handles. -/
def handleCuts : Cut Genus2 Bool where
  body := {x | ∀ v, ‖wheel v x‖ ≠ 1}
  collars := ⋃ v, collar v
  bodyOpen := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_ne_fun (by fun_prop) continuous_const
  collarsOpen := isOpen_iUnion collar_open
  cover := fun x => by
    by_cases h : ∀ v, ‖wheel v x‖ ≠ 1
    · exact .inl h
    · push Not at h
      obtain ⟨v,hv⟩ := h
      exact .inr (mem_iUnion.mpr ⟨v,by change (1/2:ℝ) < ‖wheel v x‖; rw [hv]; norm_num⟩)
  lip := lipAt
  stable := by
    rintro x ⟨hb,hc⟩
    obtain ⟨v,hv⟩ := mem_iUnion.mp hc
    have cs := (sign v).continuous
    rcases lt_or_gt_of_ne (sign_ne hv (hb v)) with k | k
    · filter_upwards [(collar_open v).mem_nhds hv,(isOpen_lt cs (continuous_const (y := (0:ℝ)))).mem_nhds k] with y hy sy
      rw [lip_collar hy,lip_collar hv,if_neg (not_lt.mpr (le_of_lt sy)),if_neg (not_lt.mpr k.le)]
    · filter_upwards [(collar_open v).mem_nhds hv,(isOpen_lt (continuous_const (y := (0:ℝ))) cs).mem_nhds k] with y hy sy
      rw [lip_collar hy,lip_collar hv,if_pos sy,if_pos k]

lemma body_tile (z : Sheet) : Words.tile [HandleWord 2] 0 z ∈ handleCuts.body ↔
    (spin false z).re ≠ r ∧ (spin true z).re ≠ r := by
  change (∀ v, _) ↔ _
  simp only [Bool.forall_bool,norm_tile,ne_eq,bump_one]

/-- A convex part of the turned polygon is connected. -/
lemma convex_part (v : Bool) {K : Set ℂ} (hK : Convex ℝ K) :
    IsPreconnected {z : Sheet | spin v z ∈ K} := by
  rw [← (IsInducing.subtypeVal (t := Metric.closedBall (0:ℂ) 1)).isPreconnected_image]
  have e : Subtype.val '' {z : Sheet | spin v z ∈ K} =
      Metric.closedBall (0:ℂ) 1 ∩ (LinearMap.mulRight ℝ ((dir v : Circle) : ℂ)) ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z.2,hz⟩
    · rintro ⟨h,k⟩; exact ⟨⟨w,h⟩,k,rfl⟩
  rw [e]
  exact ((convex_closedBall _ _).inter (hK.linear_preimage _)).isPreconnected

lemma strip_convex (a b : ℝ) : Convex ℝ {w : ℂ | a < w.re ∧ w.re < b} :=
  (convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)

lemma real_norm {x : ℝ} (h : |x| ≤ 1) : ‖(x : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real]

theorem handleCuts_linked : handleCuts.Linked := by
  let q := Words.tile [HandleWord 2] 0
  have hr := r_low
  have hr' := r_high
  let M : Set Sheet := {z | spin false z ∈ {w : ℂ | -r < w.re ∧ w.re < r}}
  let P (v : Bool) : Set Sheet := {z | spin v z ∈ {w : ℂ | r < w.re}}
  have hM : IsPreconnected M := convex_part false (strip_convex _ _)
  have hP (v) : IsPreconnected (P v) := convex_part v (convex_halfSpace_re_gt r)
  have other (z) : (spin true z).re = -(spin false z).re := by rw [spin_true,Complex.neg_re]
  -- the seam of the other label joins each small piece to the middle
  have joint (v : Bool) : (q '' M ∩ q '' P v).Nonempty := by
    let h : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
    have m := (handle_seams 2).meet (c := 2*(if v then 1 else 0)+1) (by cases v <;> norm_num) h
    have len : (HandleWord 2).length = 8 := handle_length 2
    rw [len] at m
    have hs : (toward false h).val = 1/2 := by change 1-(1/2:ℝ) = 1/2; norm_num
    have hv : h.val = 1/2 := rfl
    refine ⟨_,⟨_,?_,m.symm⟩,⟨_,?_,rfl⟩⟩
    · change -r < (spin false _).re ∧ (spin false _).re < r
      have : (spin false (Words.side 8 (4*((2*(if v then 1 else 0)+1)/2)+(2*(if v then 1 else 0)+1)%2+2)
          (toward false h))).re = 0 := by
        rw [spin_side,exp_re,hs,turned]
        cases v <;> norm_num
        · rw [show 2*Real.pi*(7/16) - 3*Real.pi/8 = Real.pi/2 by ring,Real.cos_pi_div_two]
        · rw [show 2*Real.pi*(15/16) - 3*Real.pi/8 = Real.pi/2+Real.pi by ring,
            Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
      rw [this]; constructor <;> linarith
    · change r < (spin v _).re
      have : (spin v (Words.side 8 (4*((2*(if v then 1 else 0)+1)/2)+(2*(if v then 1 else 0)+1)%2)
          h)).re = 1 := by
        rw [spin_side,exp_re,hv,turned]
        cases v <;> norm_num
        · rw [show 2*Real.pi*(3/16) - 3*Real.pi/8 = 0 by ring,Real.cos_zero]
        · rw [show 2*Real.pi*(11/16) - (3*Real.pi/8+Real.pi) = 0 by ring,Real.cos_zero]
      rw [this]; linarith
  have body : handleCuts.body = q '' M ∪ (q '' P false ∪ q '' P true) := by
    ext x
    obtain ⟨z,rfl⟩ := tile_onto _ x
    constructor
    · intro h
      obtain ⟨a,b⟩ := (body_tile z).mp h
      rw [other] at b
      rcases lt_or_gt_of_ne a with a | a
      · rcases lt_or_gt_of_ne b with b | b
        · exact .inl ⟨z,⟨by linarith,a⟩,rfl⟩
        · exact .inr (.inr ⟨z,by change r < _; rw [other]; exact b,rfl⟩)
      · exact .inr (.inl ⟨z,a,rfl⟩)
    · rintro (⟨y,hy,e⟩ | ⟨y,hy,e⟩ | ⟨y,hy,e⟩) <;> rw [← e] <;> refine (body_tile y).mpr ?_ <;> rw [other]
      · exact ⟨hy.2.ne,by have := hy.1; intro k; linarith⟩
      · have : r < (spin false y).re := hy
        exact ⟨this.ne',by intro k; linarith⟩
      · have : r < (spin true y).re := hy
        rw [other] at this
        exact ⟨by intro k; linarith,this.ne'⟩
  have cq : Continuous q := (Words.tile [HandleWord 2] 0).continuous
  let strip (v : Bool) : Set Sheet := {z | spin v z ∈ {w : ℂ | r-1/16 < w.re ∧ w.re < r+1/16}}
  have hW (v) : IsPreconnected (q '' strip v) :=
    (convex_part v (strip_convex _ _)).image _ cq.continuousOn
  have inW (v) (z) : z ∈ strip v ↔ q z ∈ collar v := by
    rw [collar_tile,abs_lt]
    change _ ∧ _ ↔ _
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have subW (v) : q '' strip v ⊆ handleCuts.collars := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨v,(inW v z).mp hz⟩
  have near (v : Bool) (e : ℝ) (e0 : e ≠ 0) (e1 : |e| < 1/16) : ∃ x ∈ q '' strip v,
      x ∈ handleCuts.body ∧ handleCuts.lip x = if 0 < e then some v else none := by
    have b := abs_lt.mp e1
    have n : ‖((r+e : ℝ) : ℂ)‖ ≤ 1 := real_norm (abs_le.mpr ⟨by linarith,by linarith⟩)
    let z := pt v ((r+e : ℝ) : ℂ) n
    have sz : (spin v z).re = r+e := by rw [spin_pt,Complex.ofReal_re]
    have so : (spin (!v) z).re = -(r+e) := by rw [spin_not,Complex.neg_re,sz]
    have hz : z ∈ strip v := by
      change r-1/16 < (spin v z).re ∧ (spin v z).re < r+1/16
      rw [sz]; constructor <;> linarith
    refine ⟨q z,⟨z,hz,rfl⟩,?_,?_⟩
    · intro u
      rw [norm_tile,ne_eq,bump_one]
      by_cases hu : u = v
      · rw [hu,sz]; intro k; exact e0 (by linarith)
      · rw [Bool.eq_not_of_ne hu,so]; intro k; linarith
    · have c := (inW v z).mp hz
      change lipAt (q z) = _
      have pos : 0 < bump (spin v z).re := by
        rw [← norm_tile]; exact norm_pos_iff.mpr (collar_ne c)
      rw [lip_collar c,sign_tile,sz,add_sub_cancel_left]
      rw [sz] at pos
      simp only [mul_pos_iff_of_pos_left pos]
  refine ⟨⟨⟨q (pt false 0 (by simp)),?_⟩,?_⟩,fun x hx => ?_,fun v => ?_⟩
  · rw [body]
    refine .inl ⟨_,?_,rfl⟩
    change -r < (spin false _).re ∧ (spin false _).re < r
    rw [spin_pt,Complex.zero_re]; constructor <;> linarith
  · rw [body,← union_assoc]
    have a := (hM.image q cq.continuousOn).union' (joint false) ((hP false).image q cq.continuousOn)
    refine a.union' ?_ ((hP true).image q cq.continuousOn)
    exact (joint true).mono (inter_subset_inter_left _ subset_union_left)
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    obtain ⟨z,rfl⟩ := tile_onto _ x
    obtain ⟨y,hy,hb,hl⟩ := near v (-(1/32)) (by norm_num) (by rw [abs_neg]; norm_num [abs_of_pos])
    exact ⟨_,subW v,hW v,⟨z,(inW v z).mpr hv,rfl⟩,y,hy,hb,hl.trans (if_neg (by norm_num))⟩
  · obtain ⟨x,hx,xb,xl⟩ := near v (1/32) (by norm_num) (by norm_num [abs_of_pos])
    obtain ⟨y,hy,hb,hl⟩ := near v (-(1/32)) (by norm_num) (by rw [abs_neg]; norm_num [abs_of_pos])
    exact ⟨_,subW v,hW v,⟨x,hx,xb,xl.trans (if_pos (by norm_num))⟩,
      y,hy,hb,hl.trans (if_neg (by norm_num))⟩

/-! ### The cut circles -/

def chordAt (x : ℝ) : ℂ := ⟨r,r*(2*climb x-1)⟩

lemma climb_bounds (x : ℝ) : 0 ≤ climb x ∧ climb x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma chordAt_norm (x : ℝ) : ‖chordAt x‖ ≤ 1 := by
  have b := climb_bounds x
  rw [← sq_le_one_iff₀ (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply]
  change r*r + r*(2*climb x-1)*(r*(2*climb x-1)) ≤ 1
  have := r_sq
  have c : (2*climb x-1)^2 ≤ 1 := by nlinarith
  nlinarith

lemma chordAt_cont : Continuous chordAt := by
  have : chordAt = fun x => (r : ℂ) + (r*(2*climb x-1) : ℝ) * Complex.I := by
    funext x; exact (Complex.mk_eq_add_mul_I _ _).trans rfl
  rw [this]
  have := climb_cont
  fun_prop

lemma wheel_chord {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : wheelAt (chordAt x) = -(Wrap x : Circle) := by
  have rp : 0 < r := by linarith [r_low]
  have e : √(max (1-r^2) (1/4)) = r := by
    rw [r_sq,max_eq_left (by norm_num),show (1:ℝ)-1/2 = r^2 by rw [r_sq]; norm_num,Real.sqrt_sq rp.le]
  change (bump r : ℂ) * Complex.exp ((Real.pi*(r*(2*climb x-1)/√(max (1-r^2) (1/4))) : ℝ) * Complex.I) = _
  rw [e,bump_r,climb_mid h0 h1,mul_div_cancel_left₀ _ rp.ne']
  have w : ((Wrap x : Circle) : ℂ) = Complex.exp ((2*Real.pi*x : ℝ)*Complex.I) := Circle.coe_exp _
  rw [w,show ((Real.pi*(2*x-1) : ℝ) : ℂ)*Complex.I = (2*Real.pi*x : ℝ)*Complex.I - Real.pi*Complex.I by
    push_cast; ring,Complex.exp_sub,Complex.exp_pi_mul_I,div_neg,div_one,Complex.ofReal_one,one_mul]

/-- The chord of each handle closes up to a simple closed curve. -/
lemma exists_cut (v : Bool) : ∃ c : C(Circle,Genus2), (∀ z, wheel v (c z) = -z) ∧
    ∀ x : Genus2, ‖wheel v x‖ = 1 → x ∈ range c := by
  let q := Words.tile [HandleWord 2] 0
  have rp : 0 < r := by linarith [r_low]
  let G : ℝ → Genus2 := fun x => q (pt v (chordAt x) (chordAt_norm x))
  have hG : Continuous G := by
    refine q.continuous.comp (Continuous.subtype_mk ?_ _)
    have := chordAt_cont
    fun_prop
  have closed : G 0 = G (1 : ℕ) := by
    let h : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
    have m := (handle_seams 2).meet (c := 2*(if v then 1 else 0)) (by cases v <;> norm_num) h
    have len : (HandleWord 2).length = 8 := handle_length 2
    rw [len] at m
    have hs : (toward false h).val = 1/2 := by change 1-(1/2:ℝ) = 1/2; norm_num
    have hv : h.val = 1/2 := rfl
    have at_ (y : Sheet) (x : ℝ) (e : spin v y = chordAt x) : q y = G x := by
      change q y = q (pt v (chordAt x) _)
      congr 1
      rw [← pt_spin v y]
      congr 1
    have c4 : Real.cos (Real.pi/4) = r := Real.cos_pi_div_four
    have s4 : Real.sin (Real.pi/4) = r := Real.sin_pi_div_four
    have im (x : ℝ) : ((Circle.exp x : Circle) : ℂ).im = Real.sin x := by
      rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    refine (at_ _ 0 ?_).symm.trans (m.trans (at_ _ _ ?_))
    · have a : turned v ((4*(2*(if v then 1 else 0)/2)+2*(if v then 1 else 0)%2 : ℕ)+h.val) =
          -(Real.pi/4) := by
        rw [hv,turned]; cases v <;> norm_num <;> ring
      rw [spin_side,a]
      refine Complex.ext ?_ ?_
      · rw [exp_re,Real.cos_neg,c4]; rfl
      · rw [im,Real.sin_neg,s4]
        change -r = r*(2*climb 0-1)
        rw [climb_low le_rfl]; ring
    · have a : turned v ((4*(2*(if v then 1 else 0)/2)+2*(if v then 1 else 0)%2+2 : ℕ)+
          (toward false h).val) = Real.pi/4 := by
        rw [hs,turned]; cases v <;> norm_num <;> ring
      rw [spin_side,a]
      refine Complex.ext ?_ ?_
      · rw [exp_re,c4]; rfl
      · rw [im,s4]
        change r = r*(2*climb (1:ℕ)-1)
        rw [climb_high (by norm_num)]; ring
  obtain ⟨c,hc⟩ := weave one_pos G hG closed
  have at_c (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : c (Wrap x) = G x := by
    have := hc x h0 (by rw [Nat.cast_one]; exact h1)
    rwa [Nat.cast_one,div_one] at this
  refine ⟨c,fun z => ?_,fun x hx => ?_⟩
  · obtain ⟨x,h0,h1,rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ Wrap x = z := by
      obtain ⟨s,rfl⟩ := loop_surj z
      exact ⟨s.val,s.2.1,s.2.2,rfl⟩
    rw [at_c x h0 h1]
    change wheel v (q _) = _
    rw [wheel_tile,spin_pt,wheel_chord h0 h1]
  · obtain ⟨z,rfl⟩ := tile_onto _ x
    rw [norm_tile,bump_one] at hx
    have n := spin_norm v z
    rw [← sq_le_one_iff₀ (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply,hx] at n
    have rr := r_sq
    have s : ((spin v z).im/r)^2 ≤ 1 := by
      rw [div_pow,div_le_one (by positivity)]; nlinarith
    have b := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp s)
    let y := ((spin v z).im/r+1)/2
    have y0 : 0 ≤ y := by change 0 ≤ (_+1)/2; linarith
    have y1 : y ≤ 1 := by change (_+1)/2 ≤ 1; linarith
    refine ⟨Wrap y,?_⟩
    rw [at_c y y0 y1]
    change q (pt v (chordAt y) _) = q z
    congr 1
    rw [← pt_spin v z]
    congr 1
    refine Complex.ext hx.symm ?_
    change r*(2*climb y-1) = _
    rw [climb_mid y0 y1]
    change r*(2*(((spin v z).im/r+1)/2)-1) = _
    field_simp; ring

def cut (v : Bool) : C(Circle,Genus2) := (exists_cut v).choose
lemma wheel_cut (v : Bool) (z : Circle) : wheel v (cut v z) = -z := (exists_cut v).choose_spec.1 z
lemma cut_range (v : Bool) : range (cut v) = {x | ‖wheel v x‖ = 1} := by
  refine Subset.antisymm ?_ fun x hx => (exists_cut v).choose_spec.2 x hx
  rintro _ ⟨z,rfl⟩
  change ‖wheel v (cut v z)‖ = 1
  rw [wheel_cut,norm_neg,Circle.norm_coe]

end HandleCuts
open HandleCuts

/-- The two-handled torus can be cut along both of its handles: two disjoint circles whose
complement is connected, each with a collar whose two sides are its upper and lower lips. -/
theorem p174_l16 : SumOf Torus Torus (Pasted [HandleWord 2]) ∧ handleCuts.Linked ∧
    (∀ v, IsEmbedding (cut v)) ∧ Disjoint (range (cut false)) (range (cut true)) ∧
    handleCuts.bodyᶜ = range (cut false) ∪ range (cut true) := by
  haveI : T2Space Genus2 := (handles 1).1.1
  refine ⟨figure_4_27,handleCuts_linked,fun v => ?_,?_,?_⟩
  · refine ((cut v).continuous.isClosedEmbedding fun a b h => ?_).isEmbedding
    have := congrArg (wheel v) h
    rw [wheel_cut,wheel_cut] at this
    exact Circle.ext (neg_injective this)
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z,rfl⟩ h
    rw [cut_range] at h
    have n : wheel false (cut false z) ≠ 0 := by
      rw [wheel_cut]; exact neg_ne_zero.mpr (Circle.coe_ne_zero z)
    have k := other_zero n
    rw [Bool.not_false] at k
    have : ‖wheel true (cut false z)‖ = 1 := h
    rw [k,norm_zero] at this
    exact zero_ne_one this
  · rw [cut_range,cut_range]
    ext x
    change (¬ ∀ v, _) ↔ _
    rw [Bool.forall_bool]
    simp only [ne_eq,not_and_or,not_not]
    rfl
abbrev CutBothHandles := p174_l16

/-- A connected covering with `n` sheets has one handle more than it has sheets. -/
private lemma covers_handles {X : Type} [TopologicalSpace X] [ConnectedSpace X] {q : X → Genus2}
    {n : ℕ} (hn : n ≠ 0) (cov : IsCoveringMap q) (num : ∀ y, Nat.card ↥(q ⁻¹' {y}) = n) :
    Nonempty (X ≃ₜ Pasted [HandleWord (n+1)]) := by
  haveI : T2Space Genus2 := (handles 1).1.1
  haveI : T2Space X := by
    refine ⟨fun x y ne => ?_⟩
    by_cases e : q x = q y
    · exact cov.isSeparatedMap x y e ne
    · obtain ⟨U,V,hU,hV,xU,yV,d⟩ := t2_separation e
      exact ⟨_,_,hU.preimage cov.continuous,hV.preimage cov.continuous,xU,yV,d.preimage _⟩
  refine connected_genus cov fun y => ?_
  haveI := Nat.finite_of_card_ne_zero ((num y).trans_ne hn)
  exact ⟨Finite.equivFinOfCardEq (num y)⟩

/-- The space glued from sheets over the cut surface has one handle more than it has sheets. -/
lemma glued_handles {n : ℕ} [NeZero n] {p : Bool → Equiv.Perm (Fin n)} (h : Drawing handleCuts p) :
    Nonempty ((example_7_20 handleCuts p).TotalSpace ≃ₜ Pasted [HandleWord (n+1)]) :=
  haveI := h.2.2
  covers_handles (NeZero.ne n) h.1 h.2.1

/-- Exercise 7.13 on the surface itself: two sheets exchanged at one cut form a connected double
covering of the two-handled torus, and it is the torus with three handles. -/
theorem exercise_7_13_surface : SumOf Torus Torus (Pasted [HandleWord 2]) ∧
    Drawing handleCuts twoCuts ∧
    Nonempty ((example_7_20 handleCuts twoCuts).TotalSpace ≃ₜ Pasted [HandleWord 3]) :=
  ⟨figure_4_27,exercise_7_13 _ handleCuts_linked,glued_handles (exercise_7_13 _ handleCuts_linked)⟩
abbrev DoubleCoverOfTwoHandles := exercise_7_13_surface

/-- The four-sheeted covering of Example 7.20 is the torus with five handles. -/
theorem p175_l04_surface : Drawing handleCuts fourCuts ∧
    Nonempty ((example_7_20 handleCuts fourCuts).TotalSpace ≃ₜ Pasted [HandleWord 5]) :=
  ⟨figure_7_23 _ handleCuts_linked,glued_handles (figure_7_23 _ handleCuts_linked)⟩
abbrev FourSheetsGiveFiveHandles := p175_l04_surface

/-- Exercise 7.14 on the surface itself: the prescribed five sheets form a connected covering of
the two-handled torus, and it is the torus with six handles. -/
theorem exercise_7_14_surface : SumOf Torus Torus (Pasted [HandleWord 2]) ∧
    Drawing handleCuts fiveCuts ∧
    Nonempty ((example_7_20 handleCuts fiveCuts).TotalSpace ≃ₜ Pasted [HandleWord 6]) :=
  ⟨figure_4_27,exercise_7_14 _ handleCuts_linked,glued_handles (exercise_7_14 _ handleCuts_linked)⟩
abbrev FiveSheetsOverTwoHandles := exercise_7_14_surface

end
end Kinsey.TopologyOfSurfaces.Chapter07
