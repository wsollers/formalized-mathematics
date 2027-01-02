import Kinsey.TopologyOfSurfaces.Chapter04.AssemblyNeighborhoods
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
The flat pieces from which a two-complex is built (pages 59 to 61): convex polygons and loose
segments. Close to an inner point of a side a polygon is a half-disc, and close to a corner it is
a sector.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Flats
open Set Metric Topology Filter
noncomputable section

local notation "I" => unitInterval

/-- Positive when `b` points to the left of `a`. -/
def cross (a b : ℂ) : ℝ := a.re*b.im-a.im*b.re

lemma cross_cont (a b : ℂ) : Continuous fun z => cross a (z-b) := by unfold cross; fun_prop

/-- Corners listed counterclockwise; every other corner lies strictly to the left of each side. -/
structure Polygon where
  n : ℕ
  three : 3 ≤ n
  corner : ZMod n → ℂ
  turn : ∀ k j, j ≠ k → j ≠ k+1 → 0 < cross (corner (k+1)-corner k) (corner j-corner k)

namespace Polygon
variable (P : Polygon)

/-- How far `z` lies to the left of side `k`, scaled by the length of that side. -/
def height (k : ZMod P.n) (z : ℂ) : ℝ := cross (P.corner (k+1)-P.corner k) (z-P.corner k)

def region : Set ℂ := {z | ∀ k, 0 ≤ P.height k z}

lemma one_ne : (1 : ZMod P.n) ≠ 0 := fun h => by
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 P.n).mp (by exact_mod_cast h))
  have := P.three; omega

lemma two_ne : (1+1 : ZMod P.n) ≠ 0 := fun h => by
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 P.n).mp (by push_cast; rw [← h]; norm_num))
  have := P.three; omega

lemma height_corner (k j : ZMod P.n) : (P.height k (P.corner j) = 0 ∧ (j = k ∨ j = k+1)) ∨
    0 < P.height k (P.corner j) := by
  by_cases a : j = k
  · subst a; left; simp [height,cross]
  by_cases b : j = k+1
  · subst b; left; exact ⟨by unfold height cross; ring,.inr rfl⟩
  · exact .inr (P.turn k j a b)

lemma height_nonneg (k j : ZMod P.n) : 0 ≤ P.height k (P.corner j) :=
  (P.height_corner k j).elim (fun h => h.1.ge) le_of_lt

lemma height_mix (k : ZMod P.n) (a b : ℂ) (s : ℝ) :
    P.height k (a+s*(b-a)) = (1-s)*P.height k a+s*P.height k b := by
  simp [height,cross]; ring

lemma height_shift (k : ZMod P.n) (y z : ℂ) :
    P.height k z = P.height k y+cross (P.corner (k+1)-P.corner k) (z-y) := by
  simp [height,cross]; ring

/-- An inner point of side `k` lies strictly to the left of every other side. -/
lemma height_inner {k j : ZMod P.n} {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    (P.height j (P.corner k+s*(P.corner (k+1)-P.corner k)) = 0 ∧ j = k) ∨
    0 < P.height j (P.corner k+s*(P.corner (k+1)-P.corner k)) := by
  rw [height_mix]
  rcases P.height_corner j k with ⟨a,a'⟩ | a <;> rcases P.height_corner j (k+1) with ⟨b,b'⟩ | b
  · left
    refine ⟨by rw [a,b]; ring,?_⟩
    rcases a' with rfl | rfl
    · rfl
    rcases b' with b' | b'
    · rw [add_assoc] at b'; exact absurd (add_eq_left.mp b') P.two_ne
    · exact absurd (add_eq_left.mp b') P.one_ne
  · right; rw [a]; have := mul_pos h0 b; linarith
  · right; rw [b]; have := mul_pos (sub_pos.mpr h1) a; linarith
  · right; have := mul_pos h0 b; have := mul_pos (sub_pos.mpr h1) a; linarith

lemma corner_ne (k : ZMod P.n) : P.corner (k+1) ≠ P.corner k := fun h => by
  have := P.turn k (k+1+1) (fun e => P.two_ne (by rw [add_assoc] at e; exact add_eq_left.mp e))
    (fun e => P.one_ne (add_eq_left.mp e))
  rw [h] at this; simp [cross] at this

/-- The polygon is bounded: the heights over its sides have a constant sum. -/
theorem bounded : Bornology.IsBounded P.region := by
  haveI : NeZero P.n := ⟨by have := P.three; omega⟩
  let S := ∑ k, P.height k 0
  have tot (z : ℂ) : ∑ k, P.height k z = S := by
    have e : ∑ k, (P.corner (k+1)-P.corner k) = 0 := by
      have q : ∑ k, P.corner (k+1) = ∑ k, P.corner k := Equiv.sum_comp (Equiv.addRight (1 : ZMod P.n)) P.corner
      rw [Finset.sum_sub_distrib,q,sub_self]
    have re := congrArg Complex.re e
    have im := congrArg Complex.im e
    simp only [Complex.re_sum,Complex.im_sum,Complex.zero_re,Complex.zero_im] at re im
    have : ∑ k, (P.height k z-P.height k 0) = 0 := by
      have q (k : ZMod P.n) : P.height k z-P.height k 0 =
          (P.corner (k+1)-P.corner k).re*z.im-(P.corner (k+1)-P.corner k).im*z.re := by
        simp [height,cross]; ring
      simp_rw [q]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,re,im]; ring
    rw [Finset.sum_sub_distrib] at this; linarith
  have up {z : ℂ} (hz : z ∈ P.region) (k) : P.height k z ≤ S := by
    rw [← tot z]; exact Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ k)
  -- two neighboring sides already bound the point
  have d := P.turn 0 (0+1+1) (fun e => P.two_ne (by rw [add_assoc] at e; exact add_eq_left.mp e))
    (fun e => P.one_ne (add_eq_left.mp e))
  set a := P.corner (0+1)-P.corner 0 with ha
  set b := P.corner (0+1+1)-P.corner (0+1) with hb
  have d' : 0 < cross a b := by
    have : cross a (P.corner (0+1+1)-P.corner 0) = cross a b := by simp [cross,ha,hb]; ring
    rwa [this] at d
  refine (Metric.isBounded_iff_subset_closedBall (P.corner (0+1))).mpr ⟨(S*‖b‖+S*‖a‖)/cross a b,fun z hz => ?_⟩
  have h0 := up hz 0
  have h1 := up hz (0+1)
  have p0 := hz 0
  have p1 := hz (0+1)
  have e0 : P.height 0 z = cross a (z-P.corner (0+1)) := by simp [height,cross,ha]; ring
  rw [e0] at h0 p0
  change 0 ≤ cross b (z-P.corner (0+1)) at p1
  change cross b (z-P.corner (0+1)) ≤ S at h1
  have key : ((cross a b : ℝ) : ℂ)*(z-P.corner (0+1)) =
      (cross a (z-P.corner (0+1)) : ℝ)*b-(cross b (z-P.corner (0+1)) : ℝ)*a := by
    apply Complex.ext <;> simp [cross] <;> ring
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀ d']
  calc ‖z-P.corner (0+1)‖*cross a b = ‖((cross a b : ℝ) : ℂ)*(z-P.corner (0+1))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg d'.le,mul_comm]
    _ ≤ _ := by
      rw [key]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg p0,Real.norm_of_nonneg p1]
      gcongr

theorem compact : IsCompact P.region := by
  refine isCompact_of_isClosed_isBounded ?_ P.bounded
  simp only [region,setOf_forall]
  exact isClosed_iInter fun k => isClosed_le continuous_const (cross_cont _ _)

/-- A side consists exactly of the points of the polygon at height zero over it. -/
theorem side_points (k : ZMod P.n) : {z ∈ P.region | P.height k z = 0} =
    {z | ∃ s : I, z = P.corner k+(s:ℝ)*(P.corner (k+1)-P.corner k)} := by
  ext z
  constructor
  · rintro ⟨hz,h⟩
    set e := P.corner (k+1)-P.corner k with he
    have e0 : 0 < e.re^2+e.im^2 := by
      have : e ≠ 0 := sub_ne_zero.mpr (P.corner_ne k)
      by_contra n
      exact this (Complex.ext (by simp; nlinarith [sq_nonneg e.re,sq_nonneg e.im]) (by simp; nlinarith [sq_nonneg e.re,sq_nonneg e.im]))
    let s := (e.re*(z-P.corner k).re+e.im*(z-P.corner k).im)/(e.re^2+e.im^2)
    have c : e.re*(z-P.corner k).im-e.im*(z-P.corner k).re = 0 := h
    have hs : z = P.corner k+s*e := by
      have : z-P.corner k = s*e := by
        apply Complex.ext
        · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,s]; field_simp; linear_combination (-e.im)*c
        · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,s]; field_simp; linear_combination e.re*c
      rw [← this]; ring
    have low : 0 ≤ s := by
      have q := hz (k-1)
      rw [hs,he,height_mix] at q
      have a : P.height (k-1) (P.corner k) = 0 := by
        unfold height cross; rw [sub_add_cancel]; ring
      have b : 0 < P.height (k-1) (P.corner (k+1)) := by
        rcases P.height_corner (k-1) (k+1) with ⟨_,b | b⟩ | b
        · exact absurd (by linear_combination b) P.two_ne
        · exact absurd (by linear_combination b) P.one_ne
        · exact b
      rw [a,mul_zero,zero_add] at q
      exact nonneg_of_mul_nonneg_left q b
    have high : s ≤ 1 := by
      have q := hz (k+1)
      rw [hs,he,height_mix] at q
      have a : P.height (k+1) (P.corner (k+1)) = 0 := by unfold height cross; simp
      have b : 0 < P.height (k+1) (P.corner k) := by
        rcases P.height_corner (k+1) k with ⟨_,b | b⟩ | b
        · exact absurd (by linear_combination -b) P.one_ne
        · exact absurd (by linear_combination -b) P.two_ne
        · exact b
      rw [a,mul_zero,add_zero] at q
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left q b)
    exact ⟨⟨s,low,high⟩,hs⟩
  · rintro ⟨s,rfl⟩
    refine ⟨fun j => ?_,?_⟩
    · rw [height_mix]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (P.height_nonneg _ _)) (mul_nonneg s.2.1 (P.height_nonneg _ _))
    · simp [height,cross]; ring

end Polygon

/-- The regular polygon with `n` sides of length one. -/
theorem unit_polygon (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : Polygon, P.n = n ∧ ∀ k, ‖P.corner (k+1)-P.corner k‖ = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  let a : ℝ := Real.pi/n
  have n0 : (0:ℝ) < n := by positivity
  have a0 : 0 < a := div_pos Real.pi_pos n0
  have full : a*n = Real.pi := by simp only [a]; field_simp
  have pos {m : ℕ} (h0 : 0 < m) (h : m < n) : 0 < Real.sin (m*a) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← full,mul_comm]; gcongr
  have s0 : 0 < Real.sin a := by simpa using pos (m := 1) one_pos (by omega)
  let w (x : ℝ) : ℂ := ⟨Real.cos (2*a*x),Real.sin (2*a*x)⟩
  have turnover (x : ℝ) (q : ℤ) : w (x+q*n) = w x := by
    have : 2*a*(x+q*n) = 2*a*x+q*(2*Real.pi) := by rw [← full]; ring
    simp only [w,this,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  let c (k : ZMod n) : ℂ := ((1/(2*Real.sin a) : ℝ) : ℂ)*w k.val
  have shift (k : ZMod n) (m : ℕ) : c (k+m) = ((1/(2*Real.sin a) : ℝ) : ℂ)*w (k.val+m) := by
    have : ((k+m).val : ℝ) = (k.val+m : ℝ)+((-(((k.val+m)/n : ℕ) : ℤ) : ℤ) : ℝ)*n := by
      have q : (k+m).val = (k.val+m)%n := by
        conv_lhs => rw [← ZMod.natCast_zmod_val k,← Nat.cast_add,ZMod.val_natCast]
      have := Nat.mod_add_div (k.val+m) n
      rw [q,Int.cast_neg,Int.cast_natCast]
      have t : (((k.val+m)%n : ℕ):ℝ)+n*(((k.val+m)/n : ℕ):ℝ) = k.val+m := by exact_mod_cast this
      linarith
    simp only [c]; rw [this,turnover]
  have diff (x y : ℝ) : w (x+y)-w x = ((2*Real.sin (a*y) : ℝ) : ℂ)*⟨-Real.sin (2*a*x+a*y),Real.cos (2*a*x+a*y)⟩ := by
    have e : 2*a*(x+y) = (2*a*x+a*y)+a*y := by ring
    have f : 2*a*x = (2*a*x+a*y)-a*y := by ring
    apply Complex.ext
    · simp only [w,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      have g := congrArg Real.cos f
      rw [Real.cos_sub] at g
      rw [e,Real.cos_add,g]; ring
    · simp only [w,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      have g := congrArg Real.sin f
      rw [Real.sin_sub] at g
      rw [e,Real.sin_add,g]; ring
  have gap (k : ZMod n) (m : ℕ) : c (k+m)-c k = ((Real.sin (a*m)/Real.sin a : ℝ) : ℂ)*
      ⟨-Real.sin (2*a*k.val+a*m),Real.cos (2*a*k.val+a*m)⟩ := by
    have z := shift k 0
    rw [Nat.cast_zero,add_zero,Nat.cast_zero,add_zero] at z
    rw [shift,z,← mul_sub,diff,← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul]; congr 1; field_simp
  refine ⟨⟨n,hn,c,fun k j h h' => ?_⟩,rfl,fun k => ?_⟩
  · obtain ⟨m,hm,rfl⟩ : ∃ m < n, j = k+(m:ℕ) := ⟨(j-k).val,ZMod.val_lt _,by rw [ZMod.natCast_zmod_val]; ring⟩
    have m0 : m ≠ 0 := by rintro rfl; exact h (by simp)
    have m1 : m ≠ 1 := by rintro rfl; exact h' (by simp)
    have g := gap k 1
    rw [Nat.cast_one,Nat.cast_one,mul_one,div_self s0.ne'] at g
    rw [g,gap]
    have v : cross (((1:ℝ):ℂ)*⟨-Real.sin (2*a*k.val+a),Real.cos (2*a*k.val+a)⟩)
        (((Real.sin (a*m)/Real.sin a : ℝ):ℂ)*⟨-Real.sin (2*a*k.val+a*m),Real.cos (2*a*k.val+a*m)⟩) =
        Real.sin (a*m)/Real.sin a*Real.sin ((m-1 : ℕ)*a) := by
      have t : ((m-1 : ℕ):ℝ)*a = (2*a*k.val+a*m)-(2*a*k.val+a) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      rw [t,Real.sin_sub (2*a*k.val+a*m)]
      simp only [cross,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; ring
    rw [v,mul_comm a]
    exact mul_pos (div_pos (pos (by omega) hm) s0) (pos (by omega) (by omega))
  · have g := gap k 1
    rw [Nat.cast_one,Nat.cast_one,mul_one,div_self s0.ne'] at g
    change ‖c (k+1)-c k‖ = 1
    rw [g,Complex.ofReal_one,one_mul,Complex.norm_def,Complex.normSq_mk,Real.sqrt_eq_one]
    nlinarith [Real.sin_sq_add_cos_sq (2*a*k.val+a)]

end
end Kinsey.TopologyOfSurfaces.Chapter04.Flats
