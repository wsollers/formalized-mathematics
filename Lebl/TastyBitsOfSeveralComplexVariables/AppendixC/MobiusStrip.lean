import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter Function Real
open scoped Topology ContDiff

namespace Mobius

/-- Use the double angle for the base circle and the ordinary angle
for a unit vector along the fiber. Increasing the parameter by π
returns to the same base point and reverses the segment. -/
def ribbon (t h : ℝ) : R 4 :=
  ![cos (2*t),sin (2*t),(h-1)*cos t,(h-1)*sin t]

def strip : Set (R 4) := {p | ∃ t h : ℝ, h ∈ Icc (0:ℝ) 2 ∧ ribbon t h = p}

def cover (x : R 2) : R 4 := ribbon (x 0) (x 1)

theorem twist (t h : ℝ) : ribbon (t+π) (2-h) = ribbon t h := by
  unfold ribbon
  rw [mul_add,cos_add_two_pi,sin_add_two_pi,cos_add_pi,sin_add_pi]
  ext i
  fin_cases i <;> simp <;> ring

theorem smooth : ContDiff ℝ ∞ cover := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [cover,ribbon] <;> fun_prop

/-- In coordinates rotated through the base angle 2a, the ratio
of the sine to one plus the cosine gives the half-angle tangent. -/
def denom (a : ℝ) (p : R 4) := 1 + (p 0 * cos (2*a) + p 1 * sin (2*a))
def numer (a : ℝ) (p : R 4) := p 1 * cos (2*a) - p 0 * sin (2*a)
def longitude (a : ℝ) (p : R 4) := a + arctan (numer a p / denom a p)
def height (a : ℝ) (p : R 4) :=
  1 + (p 2 * cos (longitude a p) + p 3 * sin (longitude a p))
def back (a : ℝ) (p : R 4) : R 2 := ![longitude a p,height a p]

lemma denomValue (a t h : ℝ) : denom a (ribbon t h) = 2*cos (t-a)^2 := by
  change 1 + (cos (2*t)*cos (2*a) + sin (2*t)*sin (2*a)) = _
  rw [← cos_sub,← mul_sub,cos_two_mul]
  ring

lemma ratio (a t h : ℝ) (nz : cos (t-a) ≠ 0) :
    numer a (ribbon t h) / denom a (ribbon t h) = tan (t-a) := by
  rw [denomValue]
  change (sin (2*t)*cos (2*a) - cos (2*t)*sin (2*a)) / _ = _
  rw [← sin_sub,← mul_sub,sin_two_mul,tan_eq_sin_div_cos]
  field_simp

lemma projection (a t h : ℝ) :
    height a (ribbon t h) = 1 + (h-1)*cos (t-longitude a (ribbon t h)) := by
  rw [cos_sub]
  unfold height
  change 1 + ((h-1)*cos t * _ + (h-1)*sin t * _) = _
  ring

lemma recenter (a t h : ℝ) (pos : 0 < denom a (ribbon t h)) :
    sin (t-longitude a (ribbon t h)) = 0 := by
  have nz : cos (t-a) ≠ 0 := by
    intro zero
    simp [denomValue,zero] at pos
  let b := arctan (tan (t-a))
  have eq : sin b / cos b = sin (t-a) / cos (t-a) := by
    rw [← tan_eq_sin_div_cos,← tan_eq_sin_div_cos]
    exact tan_arctan _
  have cross := (div_eq_div_iff (cos_arctan_pos _).ne' nz).mp eq
  rw [longitude,ratio a t h nz,← sub_sub,sin_sub]
  apply sub_eq_zero.mpr
  exact cross.symm.trans (mul_comm _ _)

lemma shifted {t u : ℝ} (same : sin (t-u) = 0) (h : ℝ) :
    ribbon u (1 + (h-1)*cos (t-u)) = ribbon t h := by
  have sq : cos (t-u)^2 = 1 := by
    simpa [same] using sin_sq_add_cos_sq (t-u)
  have c : cos t = cos (t-u) * cos u := by
    simpa only [sub_add_cancel,same,zero_mul,sub_zero] using cos_add (t-u) u
  have s : sin t = cos (t-u) * sin u := by
    simpa only [sub_add_cancel,same,zero_mul,zero_add] using sin_add (t-u) u
  have base : cos (2*(t-u)) = 1 := by rw [cos_two_mul,sq]; norm_num
  have perpendicular : sin (2*(t-u)) = 0 := by rw [sin_two_mul,same]; ring
  have first : cos (2*t) = cos (2*u) := by
    simpa [show 2*(t-u)+2*u = 2*t by ring,base,perpendicular] using cos_add (2*(t-u)) (2*u)
  have second : sin (2*t) = sin (2*u) := by
    simpa [show 2*(t-u)+2*u = 2*t by ring,base,perpendicular] using sin_add (2*(t-u)) (2*u)
  unfold ribbon
  rw [first,second,c,s]
  ext i
  fin_cases i <;> simp <;> ring

def slice (a : ℝ) : Set (R 2) :=
  {x | x 0 - a ∈ Ioo (-(π/2)) (π/2)}

lemma openSlice (a : ℝ) : IsOpen (slice a) :=
  isOpen_Ioo.preimage ((continuous_apply 0).sub continuous_const)

lemma centered (x : R 2) : x ∈ slice (x 0) := by
  simp [slice,Real.pi_pos]

lemma left {x : R 2} {a : ℝ} (hx : x ∈ slice a) :
    back a (cover x) = x := by
  have angle : longitude a (cover x) = x 0 := by
    rw [longitude,cover,ratio _ _ _ (cos_pos_of_mem_Ioo hx).ne',arctan_tan hx.1 hx.2]
    ring
  have vertical : height a (cover x) = x 1 := by
    rw [cover,projection]
    change 1 + (x 1 - 1)*cos (x 0-longitude a (cover x)) = x 1
    rw [angle,sub_self,cos_zero]
    ring
  ext i
  fin_cases i <;> simp [back,angle,vertical]

lemma denomPositive {x : R 2} {a : ℝ} (hx : x ∈ slice a) :
    0 < denom a (cover x) := by
  rw [cover,denomValue]
  exact mul_pos two_pos (sq_pos_of_pos (cos_pos_of_mem_Ioo hx))

lemma smoothBack {p : R 4} {a : ℝ} (hp : 0 < denom a p) :
    ContDiffAt ℝ ∞ (back a) p := by
  have angle : ContDiffAt ℝ ∞ (longitude a) p := by
    have d : ContDiffAt ℝ ∞ (denom a) p := by unfold denom; fun_prop
    have u : ContDiffAt ℝ ∞ (numer a) p := by unfold numer; fun_prop
    exact contDiffAt_const.add (u.div d hp.ne').arctan
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact angle
  change ContDiffAt ℝ ∞ (height a) p
  unfold height
  fun_prop

/-- A left inverse on an open angular slice gives full rank even
at the two edges of the parameter strip. -/
lemma fullRank (x : R 2) : Injective (fderiv ℝ cover x) := by
  let a := x 0
  have inv : back a ∘ cover =ᶠ[𝓝 x] id := by
    filter_upwards [(openSlice a).mem_nhds (centered x)] with y hy using left hy
  have eq := (inv.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp x ((smoothBack (denomPositive (centered x))).differentiableAt (by simp))
    (smooth.differentiable (by simp) x),fderiv_id] at eq
  intro v w h
  change ContinuousLinearMap.id ℝ (R 2) v = ContinuousLinearMap.id ℝ (R 2) w
  rw [← eq]
  simp only [ContinuousLinearMap.comp_apply,h]

lemma right {a : ℝ} {p : R 4} (inside : p ∈ strip) (pos : 0 < denom a p) :
    cover (back a p) = p ∧ 0 ≤ height a p ∧ height a p ≤ 2 := by
  obtain ⟨t,h,bounds,rfl⟩ := inside
  have same := recenter a t h pos
  change ribbon (longitude a (ribbon t h)) (height a (ribbon t h)) = ribbon t h ∧ _
  rw [projection,shifted same]
  refine ⟨rfl,?_⟩
  rcases sin_eq_zero_iff_cos_eq.mp same with he|he <;>
    rw [he] <;> constructor <;> linarith [bounds.1,bounds.2]

def window (a : ℝ) : Set (R 4) := {p | 0 < denom a p ∧ height a p < 2}

lemma openWindow (a : ℝ) : IsOpen (window a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have continuous : Continuous (denom a) := by unfold denom; fun_prop
  have ht : ContinuousAt (height a) p :=
    (continuous_apply 1).continuousAt.comp (smoothBack hp.1).continuousAt
  exact inter_mem (continuous.continuousAt (lt_mem_nhds hp.1)) (ht (gt_mem_nhds hp.2))

lemma entered {x : R 2} {a : ℝ} (hx : x ∈ slice a) (bound : x 1 < 2) :
    cover x ∈ window a := by
  refine ⟨denomPositive hx,?_⟩
  change back a (cover x) 1 < 2
  rwa [left hx]

/-- Use a half-space chart with the lower edge at height zero.
A shift by π supplies the other face of the strip. -/
def patch (a : ℝ) : Patch strip 2 where
  model := .upper 1
  V := slice a ∩ {x | x 1 < 2}
  W := window a
  openV := (openSlice a).inter (isOpen_lt (continuous_apply 1) continuous_const)
  openW := openWindow a
  φ := cover
  back := back a
  into := by
    intro x hx
    refine ⟨⟨x 0,x 1,?_,rfl⟩,entered hx.1.1 hx.1.2⟩
    exact ⟨hx.2,le_of_lt (show x 1 < 2 from hx.1.2)⟩
  onto := by
    intro p hp
    refine ⟨⟨?_,hp.2.2⟩,(right hp.1 hp.2.1).2.1⟩
    change a + arctan (numer a p / denom a p) - a ∈ Ioo (-(π/2)) (π/2)
    rw [add_sub_cancel_left]
    exact arctan_mem_Ioo _
  left := fun _ hx => left hx.1.1
  right := fun _ hp => (right hp.1 hp.2.1).1
  smooth := fun _ _ => smooth.contDiffAt
  rank := fun x _ => fullRank x
  backCont := fun _ hp => (smoothBack hp.2.1).continuousAt.continuousWithinAt

lemma ownWindow (t h : ℝ) (bound : h < 2) : ribbon t h ∈ (patch t).W := by
  change cover ![t,h] ∈ window t
  exact entered (x := ![t,h]) (a := t) (centered _) bound

theorem embedded : EmbeddedWithBoundary strip 2 := by
  rintro _ ⟨t,h,bounds,rfl⟩
  rcases bounds.2.eq_or_lt with top|low
  · refine ⟨patch (t+π),?_⟩
    rw [← twist t h]
    exact ownWindow _ _ (by linarith)
  exact ⟨patch t,ownWindow t h low⟩

/-- The entire surface is covered by the closed rectangle. -/
lemma representative (t h : ℝ) (heightBound : h ∈ Icc (0 : ℝ) 2) :
    ∃ u ∈ Icc (0 : ℝ) π, ∃ k ∈ Icc (0 : ℝ) 2, ribbon u k = ribbon t h := by
  let m := ⌊t/π⌋
  let u := t - m*π
  have low : (m : ℝ)*π ≤ t := (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  have high : t < (m+1 : ℝ)*π := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)
  have same : sin (t-u) = 0 := by rw [show t-u = m*π by unfold u; ring]; exact sin_int_mul_pi _
  refine ⟨u,⟨by unfold u; linarith,by unfold u; linarith⟩,_,?_,shifted same h⟩
  rcases sin_eq_zero_iff_cos_eq.mp same with sign|sign <;>
    rw [sign] <;> constructor <;> linarith [heightBound.1,heightBound.2]

lemma heightUnique (t : ℝ) : Injective (ribbon t) := by
  intro h k eq
  have identity (s : ℝ) : back t (ribbon t s) 1 = s := by
    change back t (cover ![t,s]) 1 = s
    rw [left (a := t) (x := ![t,s]) (centered _)]
    rfl
  exact (identity h).symm.trans ((congrArg (fun p => back t p 1) eq).trans (identity k))

lemma seam (h : ℝ) : ribbon π (2-h) = ribbon 0 h := by
  simpa only [zero_add] using twist 0 h

/-- Exactly the two vertical ends of the rectangle are identified,
and with opposite heights. -/
theorem fibers {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) π) (hu : u ∈ Icc (0 : ℝ) π)
    (h k : ℝ) :
    ribbon t h = ribbon u k ↔
      (t = u ∧ h = k) ∨ (t = 0 ∧ u = π ∧ 2-h = k) ∨ (t = π ∧ u = 0 ∧ h = 2-k) := by
  constructor
  · intro eq
    have c : cos (2*t) = cos (2*u) := congrFun eq 0
    have s : sin (2*t) = sin (2*u) := congrFun eq 1
    have base : cos (2*(t-u)) = 1 := by
      rw [mul_sub,cos_sub,c,s]
      nlinarith [sin_sq_add_cos_sq (2*u)]
    rcases (show -π ≤ t-u by linarith [ht.1,hu.2]).eq_or_lt with leftEnd|low
    · have z : t = 0 := by linarith [ht.1,hu.2]
      have last : u = π := by linarith
      subst t u
      exact Or.inr (Or.inl ⟨rfl,rfl,heightUnique π ((seam h).trans eq)⟩)
    rcases (show t-u ≤ π by linarith [ht.2,hu.1]).eq_or_lt with rightEnd|high
    · have z : u = 0 := by linarith [ht.2,hu.1]
      have last : t = π := by linarith
      subst t u
      exact Or.inr (Or.inr ⟨rfl,rfl,heightUnique π (eq.trans (seam k).symm)⟩)
    have zero := (cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < 2*(t-u))
      (by linarith)).mp base
    have same : t = u := by linarith
    subst t
    exact Or.inl ⟨rfl,heightUnique _ eq⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · rfl
  · exact (seam h).symm
  · exact seam k

abbrev Rectangle := Icc (0 : ℝ) π × Icc (0 : ℝ) 2

def roll (x : Rectangle) : strip := ⟨ribbon x.1 x.2,_,_,x.2.property,rfl⟩

lemma continuousRoll : Continuous roll := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp [ribbon] <;> fun_prop

lemma ontoRoll : Surjective roll := by
  rintro ⟨_,t,h,bounds,rfl⟩
  obtain ⟨u,hu,k,hk,eq⟩ := representative t h bounds
  exact ⟨(⟨u,hu⟩,⟨k,hk⟩),Subtype.ext eq⟩

lemma hasBoundary : (Boundary strip 2).Nonempty := by
  let x : R 2 := ![0,0]
  have inside : x ∈ source (patch 0) := by
    exact ⟨⟨centered x,show (0 : ℝ) < 2 by norm_num⟩,le_refl (0 : ℝ)⟩
  refine ⟨_,(boundary_in_chart (patch 0) inside).mpr (fun near => ?_)⟩
  have upper : Upper 1 ∈ 𝓝 x := mem_of_superset near inter_subset_right
  exact (p217_l38 (mem_of_mem_nhds upper)).mp upper rfl

end Mobius

open Mobius in
/-- Supplied realization of the example on p. 218. The Möbius strip
is a compact embedded surface with boundary, the quotient of the
closed rectangle by its reflected end identification. -/
theorem p218_l40_strip :
    EmbeddedWithBoundary strip 2 ∧ (Boundary strip 2).Nonempty ∧ IsCompact strip ∧ Topology.IsQuotientMap roll ∧
    ∀ x y : Rectangle, roll x = roll y ↔
      (x.1.val = y.1.val ∧ x.2.val = y.2.val) ∨
      (x.1.val = 0 ∧ y.1.val = π ∧ 2-x.2.val = y.2.val) ∨
      (x.1.val = π ∧ y.1.val = 0 ∧ x.2.val = 2-y.2.val) := by
  have image : (fun x : Rectangle => (roll x).val) '' univ = strip := by
    apply Subset.antisymm
    · rintro _ ⟨x,_,rfl⟩
      exact (roll x).property
    intro p hp
    obtain ⟨x,eq⟩ := ontoRoll ⟨p,hp⟩
    exact ⟨x,mem_univ _,congrArg Subtype.val eq⟩
  refine ⟨embedded,hasBoundary,?_,continuousRoll.isClosedMap.isQuotientMap continuousRoll ontoRoll,?_⟩
  · rw [← image]
    exact isCompact_univ.image (continuous_subtype_val.comp continuousRoll)
  intro x y
  rw [Subtype.ext_iff]
  exact fibers x.1.property y.1.property _ _

abbrev EmbeddedMobiusStrip := p218_l40_strip

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
