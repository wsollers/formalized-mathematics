import Lebl.BasicAnalysis2.Chapter10.Discs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Real Filter Chapter08 Chapter09 Lebl.BasicAnalysis1.Chapter05
open scoped Matrix Topology

abbrev row (y t : ℝ) := plane t y
abbrev col (x t : ℝ) := plane x t
lemma rowDeriv (y t : ℝ) : HasDerivAt (row y) (plane 1 0) t := by
  rw [← hasDerivWithinAt_univ,vectorWithin]
  intro i; fin_cases i
  · exact (hasDerivAt_id' t).hasDerivWithinAt
  exact (hasDerivAt_const t y).hasDerivWithinAt
lemma colDeriv (x t : ℝ) : HasDerivAt (col x) (plane 0 1) t := by
  rw [← hasDerivWithinAt_univ,vectorWithin]
  intro i; fin_cases i
  · exact (hasDerivAt_const t x).hasDerivWithinAt
  exact (hasDerivAt_id' t).hasDerivWithinAt

theorem p130_l45 (P Q : E 2 → ℝ) (x y a b : ℝ) :
    Work (fun z => ![P z,0]) (col x) a b = 0 ∧
    Work (fun z => ![0,Q z]) (row y) a b = 0 := by
  have e : area (fun _ => 0) a b = 0 := by
    simpa using everywhere (F := fun _ => 0) continuous_const (fun t => hasDerivAt_const t (0:ℝ)) a b
  unfold Work definition_9_2_9 Chapter09.integral Chapter09.pull
  simp [pairing,Fin.sum_univ_two,
    (rowDeriv _ _).deriv,(colDeriv _ _).deriv,plane,e]
abbrev TransverseWorkZero := p130_l45 -- 130:45-95 Vertical pieces make no contribution to the horizontal form and conversely.

def p131_l10 (ω : Form 2) (a b c d : ℝ) :=
  Work ω (row c) a b + Work ω (col b) c d + Work ω (row d) b a + Work ω (col a) d c
abbrev RectangleWork := p131_l10 -- 131:10-17 Traverse the bottom, right, top and left sides in that order, reversing the final two limits.

lemma scaledAngle {a : ℝ} (h : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun x => arctan (x/a)) (a/(a^2+t^2)) t := by
  have w : 0 < a^2+t^2 := by positivity
  have k := (hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id' t).div_const a)
  convert! k using 1
  field_simp

lemma vortexRows {c : ℝ} (h : c ≠ 0) (a b : ℝ) :
    Work angular (row c) a b = arctan (a/c)-arctan (b/c) := by
  have s : Chapter09.pull (pairing angular) (row c) = fun t => -(c/(c^2+t^2)) := by
    funext t; rw [Chapter09.pull,(rowDeriv _ _).deriv]
    simp [pairing,angular,Fin.sum_univ_two,row,plane,add_comm,neg_div]
  rw [Work,definition_9_2_9,Chapter09.integral,s,
    everywhere (f := fun t => -(c/(c^2+t^2))) (F := fun t => -arctan (t/c)) (Continuous.neg
      (Continuous.div continuous_const (by fun_prop) (fun _ => by positivity)))
      (fun t => (scaledAngle h t).neg)]
  ring

lemma vortexColumns {c : ℝ} (h : c ≠ 0) (a b : ℝ) :
    Work angular (col c) a b = arctan (b/c)-arctan (a/c) := by
  have s : Chapter09.pull (pairing angular) (col c) = fun t => c/(c^2+t^2) := by
    funext t; rw [Chapter09.pull,(colDeriv _ _).deriv]
    simp [pairing,angular,Fin.sum_univ_two,col,plane]
  rw [Work,definition_9_2_9,Chapter09.integral,s]
  exact everywhere (F := fun t => arctan (t/c))
    (Continuous.div continuous_const (by fun_prop) (fun _ => by positivity)) (scaledAngle h) a b

theorem example_10_6_5 {a b c d : ℝ} (l : a < 0) (r : 0 < b) (u : c < 0) (v : 0 < d) :
    RectangleWork angular a b c d = 2*π := by
  have x := arctan_inv_of_pos (div_pos_of_neg_of_neg l u)
  have y := arctan_inv_of_pos (div_pos r v)
  have z := arctan_inv_of_neg (div_neg_of_pos_of_neg r u)
  have w := arctan_inv_of_neg (div_neg_of_neg_of_pos l v)
  rw [inv_div] at x y z w
  rw [RectangleWork,p131_l10,vortexRows u.ne,vortexColumns r.ne',vortexRows v.ne',vortexColumns l.ne]
  linarith
abbrev VortexAroundOrigin := @example_10_6_5 -- 131:3-84 Integrate the angular form on the four oriented edges of any enclosing rectangle and pair the reciprocal arctangents.

theorem p129_l04 {r R : ℝ} (h : 0 < r) (k : r < R) (t : ℝ) :
    let γ := fun s => r • circle (-s)
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let x := xy (γ t) + ε • LeftNormal (xy (deriv γ t))
      r^2 < x 0^2 + x 1^2 ∧ x 0^2 + x 1^2 < R^2 := by
  intro γ
  have d : HasDerivAt γ ((-r) • tangent (-t)) t := by
    simpa [γ,Function.comp_def,smul_smul] using!
      (((circleD (-t)).scomp t (hasDerivAt_id' t).neg).const_smul r)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr k) h)] with ε he
  have l := (lt_div_iff₀ h).mp he.2
  have a : r < (1+ε)*r := by linarith [mul_pos he.1 h]
  have b : (1+ε)*r < R := by linarith
  let x := xy (γ t) + ε • LeftNormal (xy (deriv γ t))
  have z : x 0^2 + x 1^2 = ((1+ε)*r)^2 := by
    unfold x
    rw [d.deriv]
    simp [γ,xy,circle,LeftNormal,p128_l25,tangent,plane]
    linear_combination ((1+ε)*r)^2 * sin_sq_add_cos_sq t
  change r^2 < x 0^2 + x 1^2 ∧ x 0^2 + x 1^2 < R^2
  rw [z]
  exact ⟨by nlinarith,by nlinarith⟩
abbrev ClockwiseInnerBoundary := @p129_l04 -- 128:39-129:4 On a circular hole a clockwise traversal places the left normal in the surrounding annulus, not in the removed disc.

lemma clockwiseArc {r : ℝ} (h : 0 < r) (a b : ℝ) :
    Work angular (fun t => r • circle (-t)) a b = a-b := by
  let γ := fun t => r • circle (-t)
  have d (t : ℝ) : HasDerivAt γ ((-r) • tangent (-t)) t := by
    simpa [γ,Function.comp_def,smul_smul] using!
      (((circleD (-t)).scomp t (hasDerivAt_id' t).neg).const_smul r)
  have s : Chapter09.pull (pairing angular) γ = fun _ => -1 := by
    funext t; rw [Chapter09.pull,(d t).deriv]
    have q : (r*cos (-t))^2+(r*sin (-t))^2 = r^2 := by
      linear_combination r^2 * (sin_sq_add_cos_sq (-t))
    simp only [pairing,angular,Fin.sum_univ_two,γ,circle,tangent,plane,PiLp.smul_apply,
      smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [q]
    field_simp
    nlinarith [q,sin_sq_add_cos_sq (-t)]
  change area (Chapter09.pull (pairing angular) γ) a b = _
  rw [s,everywhere (F := fun t => -t) continuous_const (fun t => (hasDerivAt_id' t).neg)]
  ring

theorem p131_l72 {r : ℝ} (h : 0 < r) :
    Work angular (fun t => r • circle (-t)) 0 (2*π) = -(2*π) := by
  rw [clockwiseArc h,zero_sub]
abbrev ClockwiseVortex := @p131_l72 -- 131:71-84 On the clockwise circle the angular form paired with velocity is constantly minus one.

theorem p131_l85 {U : Set (E 2)} (o : IsOpen U) (c : Convex ℝ U) (z : (0:E 2) ∉ U)
    (p : Loop) (m : MapsTo p.path (Icc p.a p.b) U) : Work angular p.path p.a p.b = 0 := by
  have k : U ⊆ punctured := by
    intro x hx w
    exact z ((show x = 0 from w) ▸ hx)
  have b := Chapter09.example_9_3_7.1
  have d : ClosedForm angular U := ⟨fun i => (b.1 i).mono k,fun x hx => b.2 x (k hx)⟩
  have a := m (left_mem_Icc.mpr p.pieces.1.le)
  obtain ⟨f,h,e⟩ := theorem_9_3_6 ⟨_,Chapter09.p087_l03 o c a⟩ d
  rw [Chapter09.exercise_9_3_3 o (show PotentialOn U angular f from ⟨h.of_le (by norm_num),e⟩)
    p.pieces m,show p.path p.a = p.path p.b from p.closed,sub_self]
abbrev ExteriorVortex := @p131_l85 -- 131:85-88 Every loop in a convex open neighborhood missing zero has zero circulation.

private lemma rowAngle (c a b : ℝ) :
    Work angular (row c) a b = arctan (a/c)-arctan (b/c) := by
  by_cases h : c = 0
  · subst c
    have z : area (fun _ => 0) a b = 0 := by
      simpa using everywhere (F := fun _ => 0) continuous_const (fun t => hasDerivAt_const t (0:ℝ)) a b
    unfold Work definition_9_2_9 Chapter09.integral Chapter09.pull
    simp [pairing,
      (rowDeriv _ _).deriv,angular,row,plane,Fin.sum_univ_two,z]
  exact vortexRows h a b

private lemma columnAngle (c a b : ℝ) :
    Work angular (col c) a b = arctan (b/c)-arctan (a/c) := by
  by_cases h : c = 0
  · subst c
    have z : area (fun _ => 0) a b = 0 := by
      simpa using everywhere (F := fun _ => 0) continuous_const (fun t => hasDerivAt_const t (0:ℝ)) a b
    unfold Work definition_9_2_9 Chapter09.integral Chapter09.pull
    simp [pairing,
      (colDeriv _ _).deriv,angular,col,plane,Fin.sum_univ_two,z]
  exact vortexColumns h a b

private def side (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

private lemma cornerAngle (x y : ℝ) :
    arctan (x/y) + arctan (y/x) = side x * side y * (π/2) := by
  rcases lt_trichotomy x 0 with h|h|h <;> rcases lt_trichotomy y 0 with k|k|k
  · have v := arctan_inv_of_pos (div_pos_of_neg_of_neg h k)
    rw [inv_div] at v
    simp [side,h,k,h.not_gt,k.not_gt] <;> linarith
  · simp [k,side]
  · have v := arctan_inv_of_neg (div_neg_of_neg_of_pos h k)
    rw [inv_div] at v
    simp [side,h,k,h.not_gt] <;> linarith
  · simp [h,side]
  · simp [h,side]
  · simp [h,side]
  · have v := arctan_inv_of_neg (div_neg_of_pos_of_neg h k)
    rw [inv_div] at v
    simp [side,h,k,k.not_gt] <;> linarith
  · simp [k,side]
  have v := arctan_inv_of_pos (div_pos h k)
  rw [inv_div] at v
  simp [side,h,k] <;> linarith

theorem p131_l87 {a b c d : ℝ} (l : a ≤ b) (u : c ≤ d)
    (z : ¬(0 ∈ Icc a b ∧ 0 ∈ Icc c d)) : RectangleWork angular a b c d = 0 := by
  have s {x y : ℝ} (v : x ≤ y) (n : 0 ∉ Icc x y) : side x = side y := by
    by_cases h : 0 < x
    · simp [side,h,h.trans_le v]
    have k : y < 0 := lt_of_not_ge fun w => n ⟨le_of_not_gt h,w⟩
    simp [side,k,v.trans_lt k,h,k.not_gt]
  rw [RectangleWork,p131_l10,rowAngle,rowAngle,columnAngle,columnAngle]
  have ac := cornerAngle a c
  have ad := cornerAngle a d
  have bc := cornerAngle b c
  have bd := cornerAngle b d
  by_cases h : (0:ℝ) ∈ Icc a b
  · rw [s u (fun k => z ⟨h,k⟩)] at ac bc
    linarith
  rw [s l h] at ac ad
  linarith
abbrev OutsideRectangleWork := @p131_l87 -- 131:85-88 An axis separating the closed rectangle from the origin makes its four signed corner contributions cancel, including corners on the other axis.

def edge (x y : E 2) (t : ℝ) := x + t • (y-x)
def areaForm : Form 2 := fun z => ![-z 1/2,z 0/2]
lemma edgeWork (x y : E 2) :
    Work areaForm (edge x y) 0 1 = (x 0*y 1-x 1*y 0)/2 := by
  have d (t : ℝ) : HasDerivAt (edge x y) (y-x) t := by
    unfold edge; simpa using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have s : Chapter09.pull (pairing areaForm) (edge x y) =
      fun _ => (x 0*y 1-x 1*y 0)/2 := by
    funext t
    rw [Chapter09.pull,(d t).deriv]
    simp [areaForm,pairing,Fin.sum_univ_two,edge]; ring
  rw [Work,definition_9_2_9,Chapter09.integral,s,(example_5_1_11 zero_le_one _).2]; ring
theorem p133_l39 (x y z : E 2) :
    |Work areaForm (edge x y) 0 1 + Work areaForm (edge y z) 0 1 + Work areaForm (edge z x) 0 1| =
      |x 0*y 1+y 0*z 1+z 0*x 1-x 1*y 0-y 1*z 0-z 1*x 0|/2 := by
  rw [edgeWork,edgeWork,edgeWork,show ∀ u : ℝ, |u|/2 = |u/2| from fun u => by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]]
  congr 1; ring
abbrev TriangleCirculation := p133_l39 -- 133:37-39 The absolute work of the balanced area form on three successive segments is the unsigned shoelace expression.

end Lebl.BasicAnalysis2.Chapter10
