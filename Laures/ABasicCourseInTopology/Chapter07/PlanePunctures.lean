import Laures.ABasicCourseInTopology.Chapter07.LinkMaps
import Laures.ABasicCourseInTopology.Chapter07.Spheres

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open ContinuousMap Set Bridge
open scoped unitInterval

namespace PlaneSplit

/-- Push the half of a vertical strip to its middle point, fixing everything left of the strip. -/
def squash (δ : ℝ) (z : ℂ) : ℂ :=
  ((min (max z.re (2*z.re+δ)) 0 : ℝ) : ℂ) +
    ((z.im * min 1 (-(min (max z.re (2*z.re+δ)) 0)/δ) : ℝ) : ℂ) * Complex.I

lemma squash_cont (δ : ℝ) : Continuous (squash δ) := by unfold squash; fun_prop

variable {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ} (strip : ∀ z : ℂ, |z.re| ≤ δ → z ∈ U)
section
lemma squash_re (z : ℂ) : (squash δ z).re = min (max z.re (2*z.re+δ)) 0 := by simp [squash]
include hδ
lemma squash_far {z : ℂ} (h : z.re ≤ -δ) : squash δ z = z := by
  have e : min (max z.re (2*z.re+δ)) 0 = z.re := by
    rw [max_eq_left (by linarith),min_eq_left (by linarith)]
  have k : min 1 (-z.re/δ) = 1 := min_eq_left ((one_le_div hδ).mpr (by linarith))
  rw [squash,e,k,mul_one,Complex.re_add_im]
omit hδ in
lemma squash_near {z : ℂ} (h : -(δ/2) ≤ z.re) : squash δ z = 0 := by
  have e : min (max z.re (2*z.re+δ)) 0 = 0 := min_eq_right (le_max_of_le_right (by linarith))
  rw [squash,e]
  simp
lemma squash_strip {z : ℂ} (h : -δ ≤ z.re) : -δ ≤ (squash δ z).re := by
  rw [squash_re]
  exact le_min (le_max_of_le_left h) (by linarith)
omit hδ in
lemma squash_le (z : ℂ) : (squash δ z).re ≤ 0 := by rw [squash_re]; exact min_le_right _ _

def total (δ : ℝ) (z : ℂ) : ℂ := squash δ z - squash δ (-z)
omit hδ in
lemma total_cont : Continuous (total δ) :=
  (squash_cont δ).sub ((squash_cont δ).comp continuous_neg)

lemma total_left {z : ℂ} (h : z.re ≤ 0) : total δ z = squash δ z := by
  rw [total,squash_near (z := -z) (by rw [Complex.neg_re]; linarith),sub_zero]
lemma total_right {z : ℂ} (h : 0 ≤ z.re) : total δ z = -squash δ (-z) := by
  rw [total,squash_near (z := z) (by linarith),zero_sub]

def mix (δ t : ℝ) (z : ℂ) : ℂ := ((1-t : ℝ) : ℂ) * z + (t : ℂ) * total δ z
omit hδ in
lemma mix_re (t : ℝ) (z : ℂ) : (mix δ t z).re = (1-t)*z.re + t*(total δ z).re := by
  simp [mix,-Complex.ofReal_sub]
omit hδ in
lemma mix_cont : Continuous fun p : ℝ × ℂ => mix δ p.1 p.2 := by
  have := (total_cont (δ := δ)).comp (continuous_snd (X := ℝ))
  unfold mix
  fun_prop

include strip
lemma mix_mem {z : ℂ} (h : z ∈ U) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : mix δ t z ∈ U := by
  have keep (e : total δ z = z) : mix δ t z ∈ U := by
    have : mix δ t z = z := by rw [mix,e]; push_cast; ring
    rwa [this]
  by_cases a : z.re ≤ -δ
  · exact keep ((total_left hδ (by linarith)).trans (squash_far hδ a))
  by_cases b : δ ≤ z.re
  · refine keep ((total_right hδ (by linarith)).trans ?_)
    rw [squash_far hδ (by rw [Complex.neg_re]; linarith),neg_neg]
  push Not at a b
  apply strip
  have bd : |(total δ z).re| ≤ δ := by
    rcases le_total z.re 0 with c|c
    · rw [total_left hδ c]
      exact abs_le.mpr ⟨squash_strip hδ a.le,(squash_le z).trans hδ.le⟩
    · rw [total_right hδ c,Complex.neg_re,abs_neg]
      exact abs_le.mpr ⟨squash_strip hδ (by rw [Complex.neg_re]; linarith),(squash_le _).trans hδ.le⟩
  rw [mix_re]
  have zb : |z.re| ≤ δ := abs_le.mpr ⟨a.le,b.le⟩
  have t2 : 0 ≤ 1-t := by linarith
  calc |(1-t)*z.re + t*(total δ z).re| ≤ |(1-t)*z.re| + |t*(total δ z).re| := abs_add_le _ _
    _ = (1-t)*|z.re| + t*|(total δ z).re| := by rw [abs_mul,abs_mul,abs_of_nonneg t2,abs_of_nonneg t0]
    _ ≤ (1-t)*δ + t*δ := add_le_add (mul_le_mul_of_nonneg_left zb t2) (mul_le_mul_of_nonneg_left bd t0)
    _ = δ := by ring

omit hδ strip in
lemma mix_one (z : ℂ) : mix δ 1 z = total δ z := by simp [mix]
omit hδ strip in
lemma mix_zero (z : ℂ) : mix δ 0 z = z := by simp [mix]

lemma left_mem {z : ℂ} (h : z ∈ U) : squash δ z ∈ U ∧ (squash δ z).re ≤ 0 := by
  refine ⟨?_,squash_le z⟩
  by_cases a : z.re ≤ -δ
  · rwa [squash_far hδ a]
  · exact strip _ (abs_le.mpr ⟨squash_strip hδ (not_le.mp a).le,(squash_le z).trans hδ.le⟩)
lemma right_mem {z : ℂ} (h : z ∈ U) : -squash δ (-z) ∈ U ∧ 0 ≤ (-squash δ (-z)).re := by
  refine ⟨?_,by rw [Complex.neg_re]; linarith [squash_le (δ := δ) (-z)]⟩
  by_cases a : δ ≤ z.re
  · rwa [squash_far hδ (by rw [Complex.neg_re]; linarith),neg_neg]
  · apply strip
    rw [Complex.neg_re,abs_neg]
    exact abs_le.mpr ⟨squash_strip hδ (by rw [Complex.neg_re]; linarith),(squash_le _).trans hδ.le⟩
end

abbrev LeftPart (U : Set ℂ) := {z : ℂ // z ∈ U ∧ z.re ≤ 0}
abbrev RightPart (U : Set ℂ) := {z : ℂ // z ∈ U ∧ 0 ≤ z.re}

def originLeft : LeftPart U := ⟨0,strip 0 (by simpa using hδ.le),le_rfl⟩
def originRight : RightPart U := ⟨0,strip 0 (by simpa using hδ.le),le_rfl⟩

def toLeft : C(U,LeftPart U) :=
  ⟨fun z => ⟨squash δ z.val,left_mem hδ strip z.property⟩,
    ((squash_cont δ).comp continuous_subtype_val).subtype_mk _⟩
def toRight : C(U,RightPart U) :=
  ⟨fun z => ⟨-squash δ (-z.val),right_mem hδ strip z.property⟩,
    (((squash_cont δ).comp continuous_neg).neg.comp continuous_subtype_val).subtype_mk _⟩
def fromLeft : C(LeftPart U,U) := ⟨fun z => ⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩
def fromRight : C(RightPart U,U) := ⟨fun z => ⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩

lemma toLeft_near {z : U} (h : -(δ/2) ≤ z.val.re) : toLeft hδ strip z = originLeft hδ strip :=
  Subtype.ext (squash_near h)
lemma toRight_near {z : U} (h : z.val.re ≤ δ/2) : toRight hδ strip z = originRight hδ strip :=
  Subtype.ext (show -squash δ (-z.val) = 0 by
    rw [squash_near (by rw [Complex.neg_re]; linarith),neg_zero])

abbrev Halves := Link (originLeft hδ strip) (originRight hδ strip)
abbrev clamp (t : ℝ) : I := projIcc 0 1 zero_le_one t
lemma clamp_cont : Continuous clamp := continuous_projIcc
lemma clamp_low {t : ℝ} (h : t ≤ 0) : clamp t = 0 := projIcc_of_le_left _ h
lemma clamp_high {t : ℝ} (h : 1 ≤ t) : clamp t = 1 := projIcc_of_right_le _ h

/-- Cut the plane region along the strip and stretch its middle over the interval. -/
def cut : C(U,Halves hδ strip) where
  toFun z := if z.val.re ≤ -(δ/2) then left _ _ (toLeft hδ strip z) else
    if z.val.re ≤ δ/2 then edge _ _ (clamp (1*(z.val.re/δ+1/2))) else right _ _ (toRight hδ strip z)
  continuous_toFun := by
    have re : Continuous fun z : U => z.val.re := Complex.continuous_re.comp continuous_subtype_val
    refine ((left _ _).comp (toLeft hδ strip)).continuous.if_le
      (Continuous.if_le ((edge _ _).continuous.comp (clamp_cont.comp (by fun_prop)))
        ((right _ _).comp (toRight hδ strip)).continuous re continuous_const fun z h => ?_)
      re continuous_const fun z h => ?_
    · rw [toRight_near hδ strip h.le,finish,clamp_high]
      rw [h]; field_simp; norm_num
    · change left _ _ (toLeft hδ strip z) = _
      rw [toLeft_near hδ strip h.ge,start,if_pos (by rw [h]; linarith),clamp_low]
      rw [h]; field_simp; norm_num

def sew : C(Halves hδ strip,U) :=
  desc _ _ fromLeft fromRight (.const _ ⟨0,strip 0 (by simpa using hδ.le)⟩) rfl rfl

lemma sew_cut : ((sew hδ strip).comp (cut hδ strip)).Homotopic (.id U) := by
  symm
  refine ⟨⟨⟨fun p => ⟨mix δ p.1 p.2.val,mix_mem hδ strip p.2.property p.1.2.1 p.1.2.2⟩,?_⟩,
    fun z => Subtype.ext (mix_zero z.val),fun z => Subtype.ext ((mix_one z.val).trans ?_)⟩⟩
  · exact (mix_cont.comp (by fun_prop : Continuous fun p : I × U => ((p.1:ℝ),p.2.val))).subtype_mk _
  · change _ = (sew hδ strip (if z.val.re ≤ -(δ/2) then _ else if z.val.re ≤ δ/2 then _ else _)).val
    split
    · exact total_left hδ (by linarith)
    · next h =>
      split
      · next k =>
        rw [total,squash_near (by linarith),squash_near (by rw [Complex.neg_re]; linarith),sub_zero]
        rfl
      · next k => exact total_right hδ (by linarith)

/-- The stage where both halves are squashed and the interval is fixed. -/
def squeezed : C(Halves hδ strip,Halves hδ strip) :=
  desc _ _ ((left _ _).comp ((toLeft hδ strip).comp fromLeft))
    ((right _ _).comp ((toRight hδ strip).comp fromRight)) (edge _ _)
    ((congrArg (left _ _) (toLeft_near hδ strip (show -(δ/2) ≤ (0:ℂ).re by simp; linarith))).trans (start _ _))
    ((congrArg (right _ _) (toRight_near hδ strip (show (0:ℂ).re ≤ δ/2 by simp; linarith))).trans (finish _ _))

lemma squeeze : (ContinuousMap.id (Halves hδ strip)).Homotopic (squeezed hδ strip) := by
  have mc : Continuous fun p : I × ℂ => mix δ p.1 p.2 :=
    mix_cont.comp (by fun_prop : Continuous fun p : I × ℂ => ((p.1:ℝ),p.2))
  have ml (t : I) (z : LeftPart U) : mix δ t z.val ∈ U ∧ (mix δ t z.val).re ≤ 0 := by
    refine ⟨mix_mem hδ strip z.property.1 t.2.1 t.2.2,?_⟩
    rw [mix_re,total_left hδ z.property.2]
    have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) z.property.2
    have b := mul_nonpos_of_nonneg_of_nonpos t.2.1 (squash_le (δ := δ) z.val)
    linarith
  have mr (t : I) (z : RightPart U) : mix δ t z.val ∈ U ∧ 0 ≤ (mix δ t z.val).re := by
    refine ⟨mix_mem hδ strip z.property.1 t.2.1 t.2.2,?_⟩
    rw [mix_re,total_right hδ z.property.2,Complex.neg_re]
    have a := mul_nonneg (sub_nonneg.mpr t.2.2) z.property.2
    have b := mul_nonpos_of_nonneg_of_nonpos t.2.1 (squash_le (δ := δ) (-z.val))
    linarith
  have m0 (t : ℝ) : mix δ t 0 = 0 := by
    rw [mix,total_left hδ le_rfl,squash_near (by simp; linarith)]
    simp
  refine slide _ _ _ _
    ((left _ _).comp ⟨fun p : I × LeftPart U => ⟨mix δ p.1 p.2.val,ml p.1 p.2⟩,
      (mc.comp (by fun_prop : Continuous fun p : I × LeftPart U => (p.1,p.2.val))).subtype_mk _⟩)
    ((right _ _).comp ⟨fun p : I × RightPart U => ⟨mix δ p.1 p.2.val,mr p.1 p.2⟩,
      (mc.comp (by fun_prop : Continuous fun p : I × RightPart U => (p.1,p.2.val))).subtype_mk _⟩)
    ((edge _ _).comp .snd) (fun t => ?_) (fun t => ?_) (fun a => ?_) (fun b => ?_) (fun _ => rfl)
    (fun a => ?_) (fun b => ?_) (fun _ => rfl)
  · exact (congrArg (left _ _) (Subtype.ext (m0 t))).trans (start _ _)
  · exact (congrArg (right _ _) (Subtype.ext (m0 t))).trans (finish _ _)
  · exact congrArg (left _ _) (Subtype.ext (mix_zero a.val))
  · exact congrArg (right _ _) (Subtype.ext (mix_zero b.val))
  · exact congrArg (left _ _) (Subtype.ext ((mix_one a.val).trans (total_left hδ a.property.2)))
  · exact congrArg (right _ _) (Subtype.ext ((mix_one b.val).trans (total_right hδ b.property.2)))

lemma cut_sew : ((cut hδ strip).comp (sew hδ strip)).Homotopic (.id (Halves hδ strip)) := by
  refine ((squeeze hδ strip).trans ?_).symm
  let l : C(I × LeftPart U,Halves hδ strip) := {
    toFun p := if p.2.val.re ≤ -(δ/2) then left _ _ (toLeft hδ strip (fromLeft p.2)) else
      edge _ _ (clamp (p.1*(p.2.val.re/δ+1/2)))
    continuous_toFun := by
      have re : Continuous fun p : I × LeftPart U => p.2.val.re := by fun_prop
      refine Continuous.if_le (by fun_prop) ((edge _ _).continuous.comp (clamp_cont.comp (by fun_prop)))
        re continuous_const fun p h => ?_
      rw [toLeft_near hδ strip (show -(δ/2) ≤ p.2.val.re from h.ge),start,clamp_low]
      rw [h]
      have : -(δ/2)/δ+1/2 = 0 := by field_simp; norm_num
      rw [this,mul_zero] }
  let r : C(I × RightPart U,Halves hδ strip) := {
    toFun p := if p.2.val.re ≤ δ/2 then edge _ _ (clamp (1-p.1*(1/2-p.2.val.re/δ))) else
      right _ _ (toRight hδ strip (fromRight p.2))
    continuous_toFun := by
      have re : Continuous fun p : I × RightPart U => p.2.val.re := by fun_prop
      refine Continuous.if_le ((edge _ _).continuous.comp (clamp_cont.comp (by fun_prop))) (by fun_prop)
        re continuous_const fun p h => ?_
      rw [toRight_near hδ strip (show p.2.val.re ≤ δ/2 from h.le),finish,clamp_high]
      rw [h]
      have : 1/2-δ/2/δ = 0 := by field_simp; norm_num
      rw [this,mul_zero,sub_zero] }
  let e : C(I × I,Halves hδ strip) :=
    (edge _ _).comp ⟨fun p => clamp ((1-p.1)*p.2+p.1*(1/2)),clamp_cont.comp (by fun_prop)⟩
  have z1 : ¬ (0:ℂ).re ≤ -(δ/2) := by simp; linarith
  have z2 : (0:ℂ).re ≤ δ/2 := by simp; linarith
  refine slide _ _ _ _ l r e (fun t => ?_) (fun t => ?_) (fun a => ?_) (fun b => ?_) (fun s => ?_)
    (fun a => ?_) (fun b => ?_) (fun s => ?_)
  · refine (if_neg z1).trans (congrArg (fun s => edge _ _ (clamp s)) ?_)
    change (t:ℝ)*((0:ℂ).re/δ+1/2) = (1-t)*((0:I):ℝ)+t*(1/2)
    simp
  · refine (if_pos z2).trans (congrArg (fun s => edge _ _ (clamp s)) ?_)
    change 1-(t:ℝ)*(1/2-(0:ℂ).re/δ) = (1-t)*((1:I):ℝ)+t*(1/2)
    simp; ring
  · change (if a.val.re ≤ -(δ/2) then _ else edge _ _ (clamp (((0:I):ℝ)*_))) = left _ _ (toLeft hδ strip (fromLeft a))
    split
    · rfl
    · next h =>
      rw [toLeft_near hδ strip (show -(δ/2) ≤ a.val.re from (not_le.mp h).le),start,clamp_low (by simp)]
  · change (if b.val.re ≤ δ/2 then edge _ _ (clamp (1-((0:I):ℝ)*_)) else _) = right _ _ (toRight hδ strip (fromRight b))
    split
    · next h =>
      rw [toRight_near hδ strip (show b.val.re ≤ δ/2 from h),finish,clamp_high (by simp)]
    · rfl
  · refine congrArg (edge _ _) ?_
    change clamp ((1-((0:I):ℝ))*s+((0:I):ℝ)*(1/2)) = s
    simp [clamp]
  · change (if a.val.re ≤ -(δ/2) then _ else edge _ _ (clamp (((1:I):ℝ)*_))) =
      if a.val.re ≤ -(δ/2) then _ else if a.val.re ≤ δ/2 then _ else _
    congr 1
    rw [if_pos (show a.val.re ≤ δ/2 by linarith [a.property.2])]
    rfl
  · change (if b.val.re ≤ δ/2 then edge _ _ (clamp (1-((1:I):ℝ)*(1/2-b.val.re/δ))) else _) =
      if b.val.re ≤ -(δ/2) then _ else if b.val.re ≤ δ/2 then _ else _
    rw [if_neg (show ¬ b.val.re ≤ -(δ/2) by linarith [b.property.2])]
    congr 3
    change 1-(1:ℝ)*(1/2-b.val.re/δ) = 1*(b.val.re/δ+1/2)
    ring
  · change edge _ _ (clamp ((1-((1:I):ℝ))*s+((1:I):ℝ)*(1/2))) =
      if (0:ℂ).re ≤ -(δ/2) then _ else if (0:ℂ).re ≤ δ/2 then edge _ _ (clamp (1*((0:ℂ).re/δ+1/2))) else _
    rw [if_neg z1,if_pos z2]
    congr 2
    simp

/-- A plane region containing a vertical strip is the link of its two halves. -/
def halves : U ≃ₕ Halves hδ strip := ⟨cut hδ strip,sew hδ strip,sew_cut hδ strip,cut_sew hδ strip⟩

abbrev Missing (P : Finset ℂ) := {z : ℂ | z ∉ P}

/-- Move a point horizontally onto the closed left half-plane. -/
def press (z : ℂ) : ℂ := ((min z.re 0 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
lemma press_cont : Continuous press := by unfold press; fun_prop
lemma press_re (z : ℂ) : (press z).re = min z.re 0 := by simp [press]
lemma press_fix {z : ℂ} (h : z.re ≤ 0) : press z = z := by
  rw [press,min_eq_left h,Complex.re_add_im]

lemma press_left (P Q : Finset ℂ) (hQ : ∀ z, z ∈ Q ↔ z ∈ P ∧ z.re < 0) (hP : ∀ z ∈ P, z.re ≠ 0)
    (z : Missing Q) : press z.val ∈ Missing P ∧ (press z.val).re ≤ 0 := by
  refine ⟨fun h => ?_,by rw [press_re]; exact min_le_right _ _⟩
  rcases lt_or_ge z.val.re 0 with k|k
  · rw [press_fix k.le] at h
    exact z.property ((hQ _).mpr ⟨h,k⟩)
  · exact hP _ h (by rw [press_re,min_eq_right k])

/-- The left half of a punctured plane only sees the punctures strictly to the left. -/
def leftPlane (P Q : Finset ℂ) (hQ : ∀ z, z ∈ Q ↔ z ∈ P ∧ z.re < 0) (hP : ∀ z ∈ P, z.re ≠ 0) :
    LeftPart (Missing P) ≃ₕ Missing Q where
  toFun := ⟨fun z => ⟨z.val,fun h => z.property.1 ((hQ _).mp h).1⟩,continuous_subtype_val.subtype_mk _⟩
  invFun := ⟨fun z => ⟨press z.val,press_left P Q hQ hP z⟩,
    (press_cont.comp continuous_subtype_val).subtype_mk _⟩
  left_inv := by
    convert Homotopic.refl (ContinuousMap.id (LeftPart (Missing P))) using 1
    exact ContinuousMap.ext fun z => Subtype.ext (press_fix z.property.2)
  right_inv := by
    refine ⟨⟨⟨fun p => ⟨((1-p.1:ℝ):ℂ)*press p.2.val+((p.1:ℝ):ℂ)*p.2.val,?_⟩,?_⟩,?_,?_⟩⟩
    · intro h
      rcases lt_or_ge p.2.val.re 0 with k|k
      · have e : ((1-p.1:ℝ):ℂ)*press p.2.val+((p.1:ℝ):ℂ)*p.2.val = p.2.val := by
          rw [press_fix k.le]; push_cast; ring
        rw [e] at h
        exact p.2.property h
      · have lt := ((hQ _).mp h).2
        have e : (((1-p.1:ℝ):ℂ)*press p.2.val+((p.1:ℝ):ℂ)*p.2.val).re = p.1*p.2.val.re := by
          simp [-Complex.ofReal_sub,press_re,min_eq_right k]
        rw [e] at lt
        exact absurd (mul_nonneg p.1.2.1 k) (not_le.mpr lt)
    · have := press_cont.comp (continuous_subtype_val.comp (continuous_snd (X := I) (Y := Missing Q)))
      refine Continuous.subtype_mk ?_ _
      exact (by fun_prop : Continuous fun p : I × Missing Q => ((1-p.1:ℝ):ℂ)).mul this |>.add (by fun_prop)
    · intro z
      apply Subtype.ext
      change ((1-((0:I):ℝ):ℝ):ℂ)*press z.val+(((0:I):ℝ):ℂ)*z.val = press z.val
      simp
    · exact fun z => Subtype.ext (by simp)

def moved (e : ℂ ≃ₜ ℂ) (P : Finset ℂ) : Missing P ≃ₜ Missing (P.image e) :=
  e.subtype fun z => by
    change z ∉ P ↔ e z ∉ P.image e
    rw [e.injective.mem_finset_image]

/-- Reflecting the plane turns right halves into left halves. -/
def rightPlane (P Q : Finset ℂ) (hQ : ∀ z, z ∈ Q ↔ z ∈ P ∧ 0 < z.re) (hP : ∀ z ∈ P, z.re ≠ 0) :
    RightPart (Missing P) ≃ₕ Missing Q := by
  have back (P : Finset ℂ) (z : ℂ) : z ∈ P.image (Homeomorph.neg ℂ) ↔ -z ∈ P := by
    have := (Homeomorph.neg ℂ).injective.mem_finset_image (s := P) (a := -z)
    rwa [show (Homeomorph.neg ℂ) (-z) = z from neg_neg z] at this
  let a : RightPart (Missing P) ≃ₜ LeftPart (Missing (P.image (Homeomorph.neg ℂ))) :=
    (Homeomorph.neg ℂ).subtype fun z => by
      change (z ∉ P ∧ 0 ≤ z.re) ↔ (-z ∉ P.image (Homeomorph.neg ℂ) ∧ (-z).re ≤ 0)
      rw [back,neg_neg,Complex.neg_re,neg_nonpos]
  refine (a.toHomotopyEquiv.trans (leftPlane _ (Q.image (Homeomorph.neg ℂ)) (fun z => ?_) fun z h => ?_)).trans
    (moved (Homeomorph.neg ℂ) Q).symm.toHomotopyEquiv
  · rw [back,back,hQ,Complex.neg_re,neg_pos]
  · have := hP _ ((back P z).mp h)
    rwa [Complex.neg_re,neg_ne_zero] at this

def onePoint (a : ℂ) : Missing {a} ≃ₕ Circle :=
  ((Homeomorph.addRight (-a)).subtype (q := fun z => z ≠ 0) fun z => by
    change z ∉ ({a} : Finset ℂ) ↔ z + -a ≠ 0
    rw [Finset.mem_singleton,← sub_eq_add_neg,sub_ne_zero]).toHomotopyEquiv.trans planeRetract

/-- A puncture of greatest modulus can be separated from the others by a line. -/
lemma separate (P : Finset ℂ) (h : 2 ≤ P.card) : ∃ p ∈ P, ∃ e : ℂ ≃ₜ ℂ, 0 < (e p).re ∧
    ∀ q ∈ P.erase p, (e q).re < 0 := by
  obtain ⟨p,hp,mp⟩ := P.exists_max_image (fun z => ‖z‖) (Finset.card_pos.mp (by omega))
  have ne : (P.erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega)
  let g : ℂ → ℝ := fun z => p.re*z.re+p.im*z.im
  have lt (q : ℂ) (hq : q ∈ P.erase p) : g q < g p := by
    have n := mp q (Finset.mem_of_mem_erase hq)
    have n2 : q.re*q.re+q.im*q.im ≤ p.re*p.re+p.im*p.im := by
      rw [← Complex.normSq_apply,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) n 2
    have d : 0 < (p-q).re*(p-q).re+(p-q).im*(p-q).im := by
      rw [← Complex.normSq_apply]
      exact Complex.normSq_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)
    rw [Complex.sub_re,Complex.sub_im] at d
    change p.re*q.re+p.im*q.im < p.re*p.re+p.im*p.im
    nlinarith
  obtain ⟨m,hm,mm⟩ := (P.erase p).exists_max_image g ne
  have pz : p ≠ 0 := by
    rintro rfl
    have := lt m hm
    simp [g] at this
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (starRingEnd ℂ p) ((map_ne_zero _).mpr pz)).trans
    (Homeomorph.addRight (-(((g m+g p)/2 : ℝ) : ℂ)))
  have ev (z : ℂ) : (e z).re = g z-(g m+g p)/2 := by
    change (starRingEnd ℂ p*z+ -(((g m+g p)/2 : ℝ) : ℂ)).re = _
    rw [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    change _ = p.re*z.re+p.im*z.im-_
    ring
  refine ⟨p,hp,e,?_,fun q hq => ?_⟩
  · rw [ev]; linarith [lt m hm]
  · rw [ev]; linarith [lt m hm,mm q hq]

/-- Splitting one puncture off from the others leaves a link with a circle. -/
lemma splitOff (P : Finset ℂ) (h : 2 ≤ P.card) {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (ih : ∀ Q : Finset ℂ, Q.card+1 = P.card → Nonempty (Missing Q ≃ₕ T)) (u : T) (v : Circle) :
    Nonempty (Missing P ≃ₕ Link u v) := by
  obtain ⟨p,hp,e,pos,neg⟩ := separate P h
  let P' := P.image e
  let Q := (P.erase p).image e
  have split (z : ℂ) (hz : z ∈ P') : z = e p ∨ z ∈ Q := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    by_cases k : q = p
    · exact .inl (by rw [k])
    · exact .inr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨k,hq⟩))
  have low (z : ℂ) (hz : z ∈ Q) : z.re < 0 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact neg q hq
  have sub : Q ⊆ P' := Finset.image_subset_image (Finset.erase_subset _ _)
  have top : e p ∈ P' := Finset.mem_image_of_mem _ hp
  have off (z : ℂ) (hz : z ∈ P') : z.re ≠ 0 := by
    rcases split z hz with rfl|k
    · exact pos.ne'
    · exact (low z k).ne
  have hQ (z : ℂ) : z ∈ Q ↔ z ∈ P' ∧ z.re < 0 := by
    refine ⟨fun k => ⟨sub k,low z k⟩,fun k => ?_⟩
    rcases split z k.1 with rfl|l
    · exact absurd k.2 (not_lt.mpr pos.le)
    · exact l
  have hR (z : ℂ) : z ∈ ({e p} : Finset ℂ) ↔ z ∈ P' ∧ 0 < z.re := by
    rw [Finset.mem_singleton]
    refine ⟨?_,fun k => ?_⟩
    · rintro rfl
      exact ⟨top,pos⟩
    rcases split z k.1 with l|l
    · exact l
    · exact absurd k.2 (not_lt.mpr (low z l).le)
  obtain ⟨m,hm,mm⟩ := P'.exists_min_image (fun z => |z.re|) ⟨_,top⟩
  have mpos : 0 < |m.re| := abs_pos.mpr (off m hm)
  have strip (z : ℂ) (k : |z.re| ≤ |m.re|/2) : z ∈ Missing P' := fun l => by linarith [mm z l]
  have card : Q.card+1 = P.card := by
    rw [Finset.card_image_of_injective _ e.injective,Finset.card_erase_add_one hp]
  obtain ⟨E⟩ := ih Q card
  let A := (leftPlane P' Q hQ off).trans E
  let B := (rightPlane P' {e p} hR off).trans (onePoint (e p))
  obtain ⟨C⟩ := Bridge.congr A B (originLeft (half_pos mpos) strip) (originRight (half_pos mpos) strip)
    (PathConnectedSpace.joined _ u) (PathConnectedSpace.joined _ v)
  exact ⟨((moved e P).toHomotopyEquiv.trans (halves (half_pos mpos) strip)).trans C⟩

end PlaneSplit

lemma Chain.pathConnected {n : ℕ} {T : TopCat.{0}} (c : Chain n T) : PathConnectedSpace T := by
  induction c with
  | point => exact inferInstanceAs (PathConnectedSpace Unit)
  | circle => exact inferInstanceAs (PathConnectedSpace Circle)
  | @add n T c p q ih =>
    letI := ih
    exact ⟨⟨(mid p q).val⟩,fun a b => (joined p q a).trans (joined p q b).symm⟩

/-- The plane with `n` punctures has the homotopy type of every chain of `n` linked circles,
wherever the linking intervals are attached. -/
theorem p154_l33_plane {n : ℕ} {T : TopCat.{0}} (c : Chain n T) :
    ∀ P : Finset ℂ, P.card = n → Nonempty ({z : ℂ | z ∉ P} ≃ₕ T) := by
  induction c with
  | point =>
    intro P h
    obtain rfl := Finset.card_eq_zero.mp h
    have e : {z : ℂ | z ∉ (∅ : Finset ℂ)} = univ := by ext; simp
    obtain ⟨E⟩ := ContractibleSpace.hequiv_unit ℂ
    exact ⟨(((Homeomorph.setCongr e).trans (Homeomorph.Set.univ ℂ)).toHomotopyEquiv).trans E⟩
  | circle =>
    intro P h
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨PlaneSplit.onePoint a⟩
  | @add n T c p q ih =>
    intro P h
    letI := c.pathConnected
    exact PlaneSplit.splitOff P (by omega) (fun Q k => ih Q (by omega)) p q
abbrev PuncturedPlaneIsChain := @p154_l33_plane

end Laures.ABasicCourseInTopology.Chapter07
