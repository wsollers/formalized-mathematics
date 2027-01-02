import Kinsey.TopologyOfSurfaces.Chapter11.SewnCaps

/-! Surfaces onto which the plane is rolled up with one turn in each direction,
and the cylinder they become when cut along a meridian. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology Real
open scoped ContDiff InnerProductSpace
noncomputable section

variable {N : ℕ} {M : Set (Point N)}

/-- The plane is rolled up onto `M`: a unit step along the second axis changes
nothing, a unit step along the first axis sews the strip of width one to itself,
turned over when `ε` is minus one, and there are no further identifications. -/
structure Seamed (ε : ℝ) (q : Point 2 → M) : Prop where
  sign : ε = 1 ∨ ε = -1
  immersed : Immersed q
  onto : Function.Surjective q
  turn : ∀ x y : Point 2, x 0 = y 0 → (∃ l : ℤ, y 1 = x 1+l) → q x = q y
  pass : ∀ y, q (flip ε y+east) = q y
  apart : ∀ x y : Point 2, q x = q y → |y 0-x 0| < 1 → x 0 = y 0 ∧ ∃ l : ℤ, y 1 = x 1+l

private lemma east_zero : east 0 = 1 := rfl
private lemma east_one : east 1 = 0 := rfl

lemma flip_id : flip 1 = ContinuousLinearMap.id ℝ (Point 2) := by
  ext a i
  fin_cases i
  · rfl
  · exact one_mul _

lemma unroll_slide {F : Point 2 → M} (hF : Immersed F) (op : IsOpenMap F) {v : M → Point N}
    (tan : ∀ p, v p ∈ velocities M p.val) {L : Point 2 →L[ℝ] Point 2} {c : Point 2}
    (e : ∀ y, F (L y+c) = F y) (y : Point 2) : unroll F v (L y+c) = L (unroll F v y) := by
  refine hF.unroll_eq ?_
  have s := congrFun (congrArg DFunLike.coe (hF.slide_steep L c y)) (unroll F v y)
  rw [show slide F L c = F from funext e,hF.steep_unroll op tan] at s
  rw [e]
  exact s.symm

/-- The unit square in the plane. -/
def box : Set (Point 2) := {y | ∀ i, y i ∈ Icc (0:ℝ) 1}

lemma box_compact : IsCompact box := by
  have : box = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' univ.pi fun _ => Icc 0 1 := by
    ext y
    constructor
    · intro hy
      exact ⟨fun i => y i,fun i _ => hy i,rfl⟩
    · rintro ⟨f,hf,rfl⟩ i
      exact hf i trivial
  rw [this]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (ContinuousLinearEquiv.continuous _)

namespace Seamed
variable {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q)
include S

lemma sq : ε^2 = 1 := by
  rcases S.sign with h | h <;> rw [h] <;> norm_num

/-- Measuring from another meridian. -/
lemma start (c : ℝ) : Seamed ε (slide q (flip 1) (c•east)) where
  sign := S.sign
  immersed := S.immersed.slide (flip_inj (one_pow 2)) _
  onto p := by
    obtain ⟨y,rfl⟩ := S.onto p
    refine ⟨y-c•east,congrArg q ?_⟩
    rw [flip_id]
    exact sub_add_cancel y _
  turn x y h := fun ⟨l,k⟩ => by
    refine S.turn _ _ ?_ ⟨l,?_⟩
    · change x 0+c*1 = y 0+c*1
      rw [h]
    · change 1*y 1+c*0 = 1*x 1+c*0+l
      rw [k]; ring
  pass y := by
    refine (congrArg q ?_).trans (S.pass (flip 1 y+c•east))
    ext i
    fin_cases i
    · change y 0+1+c*1 = y 0+c*1+1
      ring
    · change 1*(ε*y 1+0)+c*0 = ε*(1*y 1+c*0)+0
      ring
  apart x y e h := by
    obtain ⟨k,l,hl⟩ := S.apart _ _ e (by
      change |(y 0+c*1)-(x 0+c*1)| < 1
      rwa [add_sub_add_right_eq_sub])
    refine ⟨add_right_cancel (k : x 0+c*1 = y 0+c*1),l,?_⟩
    change 1*y 1+c*0 = 1*x 1+c*0+l at hl
    linarith

lemma shifted (n : ℤ) : ∀ y : Point 2, ∃ z : Point 2, z 0 = y 0+n ∧ q z = q y := by
  induction n using Int.induction_on with
  | zero => exact fun y => ⟨y,by simp,rfl⟩
  | succ n ih =>
    intro y
    obtain ⟨z,hz,e⟩ := ih y
    refine ⟨flip ε z+east,?_,(S.pass z).trans e⟩
    change z 0+1 = _
    rw [hz]; push_cast; ring
  | pred n ih =>
    intro y
    obtain ⟨z,hz,e⟩ := ih y
    have k : flip ε (flip ε (z-east))+east = z := by rw [flip_twice S.sq,sub_add_cancel]
    refine ⟨flip ε (z-east),?_,(S.pass _).symm.trans ((congrArg q k).trans e)⟩
    change z 0-1 = _
    rw [hz]; push_cast; ring

/-- Every point is reached from the strip of width one. -/
lemma reach (p : M) : ∃ y : Point 2, 0 ≤ y 0 ∧ y 0 < 1 ∧ q y = p := by
  obtain ⟨y,rfl⟩ := S.onto p
  obtain ⟨z,hz,e⟩ := S.shifted (-⌊y 0⌋) y
  have a := Int.floor_le (y 0)
  have b := Int.lt_floor_add_one (y 0)
  push_cast at hz
  exact ⟨z,by linarith,by linarith,e⟩

lemma op (h : SmoothSubmanifold 2 M) : IsOpenMap q := S.immersed.opened h

lemma box_onto : q '' box = univ := eq_univ_of_forall fun p => by
  obtain ⟨y,y0,y1,rfl⟩ := S.reach p
  let z : Point 2 := !₂[y 0,Int.fract (y 1)]
  refine ⟨z,fun i => ?_,(S.turn z y rfl ⟨⌊y 1⌋,(Int.fract_add_floor _).symm⟩)⟩
  fin_cases i
  · exact ⟨y0,y1.le⟩
  · exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

lemma compact : CompactSpace M := ⟨S.box_onto ▸ box_compact.image S.immersed.cont⟩
end Seamed

/-- The part of the sphere between the two caps. -/
def band : Set UnitTwoSphere := {p | 0 ≤ p.val 2 ∧ p.val 2 ≤ tanh (2*π)}

lemma tanh_le (s t : ℝ) : tanh (2*π*s) ≤ tanh (2*π*t) ↔ s ≤ t := by
  have m : StrictMono tanh := by
    intro a b h
    have k := sinh_pos_iff.mpr (sub_pos.mpr h)
    rw [sinh_sub] at k
    rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
    linarith
  exact m.le_iff_le.trans (mul_le_mul_iff_right₀ (by positivity))

lemma roll_low (y : Point 2) : 0 ≤ (roll y).val 2 ↔ 0 ≤ y 0 := by
  have := tanh_le 0 (y 0)
  rwa [mul_zero,tanh_zero] at this

lemma roll_high (y : Point 2) : (roll y).val 2 ≤ tanh (2*π) ↔ y 0 ≤ 1 := by
  have := tanh_le (y 0) 1
  rwa [mul_one] at this

lemma band_roll {x : UnitTwoSphere} (hx : x ∈ band) : ∃ y : Point 2, 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ roll y = x := by
  obtain ⟨y,rfl⟩ := roll_onto (p := x) (by
    have := tanh_sq_lt_one (2*π)
    nlinarith [hx.1,hx.2])
  exact ⟨y,(roll_low y).mp hx.1,(roll_high y).mp hx.2,rfl⟩

open Classical in
/-- The map that closes the cylinder up to `M`. -/
def closing (q : Point 2 → M) (x : UnitTwoSphere) : M :=
  if h : x.val 2^2 < 1 then q (roll_onto h).choose else q 0

section closing
variable {ε : ℝ} {q : Point 2 → M} (S : Seamed ε q)
include S

lemma closing_roll (y : Point 2) : closing q (roll y) = q y := by
  rw [closing,dif_pos (roll_inside y)]
  have e := (roll_onto (roll_inside y)).choose_spec
  obtain ⟨a,b⟩ := (roll_eq _ _).mp e
  exact S.turn _ _ a b

/-- `M` is a cylinder whose two rims are sewn together: cutting `M` along the
meridian `q (0,t)` gives back the cylinder, and the meridian becomes two circles. -/
theorem cylinder_closed :
    ContinuousOn (closing q) band ∧ closing q '' band = univ ∧
      ∀ x ∈ band, ∀ x' ∈ band, closing q x = closing q x' ↔
        x = x' ∨ (x.val 2 = 0 ∧ x' = step S.sq x) ∨ (x'.val 2 = 0 ∧ x = step S.sq x') := by
  have hop (y : Point 2) (y0 : y 0 = 0) : closing q (step S.sq (roll y)) = closing q (roll y) := by
    rw [step_roll S.sq S.sign]
    change closing q (roll (flip ε y+east)) = _
    rw [closing_roll S,closing_roll S,S.pass]
  refine ⟨fun x hx => ?_,eq_univ_of_forall fun p => ?_,fun x hx x' hx' => ⟨fun e => ?_,?_⟩⟩
  · obtain ⟨y,-,-,rfl⟩ := band_roll hx
    have c : Continuous fun z => closing q (roll z) := by
      rw [show (fun z => closing q (roll z)) = q from funext (closing_roll S)]
      exact S.immersed.cont
    have : ContinuousAt (closing q) (roll y) :=
      (tendsto_map'_iff.mpr (c.tendsto y)).mono_left (roll_open.nhds_le y)
    exact this.continuousWithinAt
  · obtain ⟨y,y0,y1,rfl⟩ := S.reach p
    exact ⟨roll y,⟨(roll_low y).mpr y0,(roll_high y).mpr y1.le⟩,closing_roll S y⟩
  · obtain ⟨y,y0,y1,rfl⟩ := band_roll hx
    obtain ⟨z,z0,z1,rfl⟩ := band_roll hx'
    rw [closing_roll S,closing_roll S] at e
    have rim (y z : Point 2) (e : q y = q z) (y0 : y 0 = 0) (z1 : z 0 = 1) :
        roll z = step S.sq (roll y) := by
      rw [step_roll S.sq S.sign]
      obtain ⟨a,l,hl⟩ := S.apart (flip ε y+east) z ((S.pass y).trans e) (by
        change |z 0-(y 0+1)| < 1
        rw [y0,z1]; norm_num)
      exact (roll_turn (flip ε y+east) z a l hl).symm
    by_cases h : |z 0-y 0| < 1
    · exact .inl ((roll_eq y z).mpr (S.apart y z e h))
    · rw [abs_lt,not_and_or] at h
      have zero {y : Point 2} (k : y 0 = 0) : (roll y).val 2 = 0 := by
        rw [roll_two,k,mul_zero,tanh_zero]
      rcases h with h | h
      · have a : z 0 = 0 := by linarith
        have b : y 0 = 1 := by linarith
        exact .inr (.inr ⟨zero a,rim z y e.symm a b⟩)
      · have a : y 0 = 0 := by linarith
        have b : z 0 = 1 := by linarith
        exact .inr (.inl ⟨zero a,rim y z e a b⟩)
  · rintro (rfl | ⟨h,rfl⟩ | ⟨h,rfl⟩)
    · rfl
    · obtain ⟨y,y0,rfl⟩ := roll_level (s := 0) (by rw [h,mul_zero,tanh_zero])
      exact (hop y y0).symm
    · obtain ⟨y,y0,rfl⟩ := roll_level (s := 0) (by rw [h,mul_zero,tanh_zero])
      exact hop y y0
end closing

end
end Kinsey.TopologyOfSurfaces.Chapter11
