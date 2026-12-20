import Lebl.BasicAnalysis2.Chapter10.Vortex

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Real Chapter08 Chapter09 Lebl.BasicAnalysis1.Chapter05
open scoped Matrix

def cut (a b c d r : ℝ) :=
  {x : Plane | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d ∧ r^2 < x 0^2 + x 1^2}

private lemma verticalCut {a b c d : ℝ} (h : a < b) (k : c < d)
    (s : c = 0 ∨ d = 0) (r : ℝ) : TypeI (cut a b c d r) := by
  rcases s with rfl|rfl
  · refine ⟨a,b,fun t => √(r^2-t^2),fun _ => d,h,by fun_prop,continuousOn_const,?_⟩
    ext x
    change (x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo 0 d ∧ r^2 < x 0^2+x 1^2) ↔
      (x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (√(r^2-x 0^2)) d)
    constructor
    · rintro ⟨v,⟨p,q⟩,l⟩
      exact ⟨v,(Real.sqrt_lt' p).mpr (by linarith),q⟩
    rintro ⟨v,p,q⟩
    have t := (sqrt_nonneg _).trans_lt p
    exact ⟨v,⟨t,q⟩,by linarith [(Real.sqrt_lt' t).mp p]⟩
  refine ⟨a,b,fun _ => c,fun t => -√(r^2-t^2),h,continuousOn_const,by fun_prop,?_⟩
  ext x
  change (x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c 0 ∧ r^2 < x 0^2+x 1^2) ↔
    (x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c (-√(r^2-x 0^2)))
  constructor
  · rintro ⟨v,⟨p,q⟩,l⟩
    exact ⟨v,p,by linarith [(Real.sqrt_lt' (neg_pos.mpr q)).mpr (by linarith : r^2-x 0^2 < (-x 1)^2)]⟩
  rintro ⟨v,p,q⟩
  have w : √(r^2-x 0^2) < -x 1 := by linarith
  have t := (sqrt_nonneg _).trans_lt w
  exact ⟨v,⟨p,by linarith⟩,by linarith [(Real.sqrt_lt' t).mp w]⟩

theorem p131_l23 {a b c d : ℝ} (h : a < b) (k : c < d)
    (s : a = 0 ∨ b = 0) (t : c = 0 ∨ d = 0) (r : ℝ) : TypeIII (cut a b c d r) := by
  have e : (fun p : Plane => ![p 1,p 0]) ⁻¹' cut a b c d r = cut c d a b r := by
    ext z
    simp only [cut,mem_preimage,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,add_comm]
    tauto
  refine ⟨verticalCut h k t r,?_⟩
  rw [TypeII,p129_l49,e]
  exact verticalCut k h s r
abbrev QuadrantProfiles := @p131_l23 -- 131:18-24 In each quadrant the circular notch is a signed square-root graph in both directions, with the graph flat beyond the radius.

theorem p131_l19 {a b c d : ℝ} (h : a < 0) (k : 0 < b) (l : c < 0) (m : 0 < d) :
    ∃ r > 0, (∀ t : ℝ, xy (r • circle (-t)) ∈ Strip a b (fun _ => c) (fun _ => d)) ∧
      {x ∈ cut a b c d r | x 0 ≠ 0 ∧ x 1 ≠ 0} =
        cut 0 b 0 d r ∪ cut a 0 0 d r ∪ cut a 0 c 0 r ∪ cut 0 b c 0 r := by
  obtain ⟨r,p,v⟩ := exists_between (lt_min (lt_min (neg_pos.mpr h) k) (lt_min (neg_pos.mpr l) m))
  simp only [lt_min_iff] at v
  refine ⟨r,p,fun t => ?_,?_⟩
  · have e (x : ℝ) (u : |x| ≤ 1) : -r ≤ r*x ∧ r*x ≤ r := by
      rw [← abs_le,abs_mul,abs_of_pos p]; nlinarith
    have u := e _ (abs_cos_le_one (-t))
    have w := e _ (abs_sin_le_one (-t))
    change r*cos (-t) ∈ Ioo a b ∧ r*sin (-t) ∈ Ioo c d
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  ext x
  simp only [cut,mem_setOf_eq,mem_union,mem_Ioo]
  grind
abbrev CutAlongAxes := @p131_l19 -- 131:18-25 A sufficiently small centered circle is inside the rectangle; deleting the axes from the punctured region gives the four notched boxes.

theorem p131_l21 {a b c d r : ℝ} (h : a < 0) (k : 0 < b) (p : 0 < r)
    (l : c < -r) (m : r < d) : ¬TypeIII (cut a b c d r) := by
  rintro ⟨⟨u,v,f,g,_,_,_,e⟩,_⟩
  obtain ⟨y,cy,yr⟩ := exists_between l
  obtain ⟨z,rz,zd⟩ := exists_between m
  have lo : (![0,y] : Plane) ∈ cut a b c d r :=
    ⟨⟨h,k⟩,⟨cy,by change y < d; linarith⟩,by change r^2 < (0:ℝ)^2 + y^2; nlinarith⟩
  have hi : (![0,z] : Plane) ∈ cut a b c d r :=
    ⟨⟨h,k⟩,⟨by change c < z; linarith,zd⟩,by change r^2 < (0:ℝ)^2 + z^2; nlinarith⟩
  rw [e] at lo hi
  have one : f 0 < y := lo.2.1
  have two : z < g 0 := hi.2.2
  have mid : (0 : Plane) ∈ Strip u v f g := ⟨lo.1,by change f 0 < 0; linarith,
    by change 0 < g 0; linarith⟩
  rw [← e] at mid
  have bad : r^2 < (0:ℝ)^2 + 0^2 := mid.2.2
  nlinarith [sq_nonneg r]
abbrev HoleBreaksVerticalFibers := @p131_l21 -- 131:20-23 A vertical section through the origin contains points on both sides of the hole but not their intervening center.

private lemma axial (a b : ℝ) :
    Work angular (row 0) a b = 0 ∧ Work angular (col 0) a b = 0 := by
  have z : area (fun _ => 0) a b = 0 := by
    simpa using everywhere (F := fun _ => (0:ℝ)) continuous_const (fun t => hasDerivAt_const t 0) a b
  unfold Work definition_9_2_9 Chapter09.integral Chapter09.pull
  simp [pairing,angular,
    (rowDeriv _ _).deriv,(colDeriv _ _).deriv,row,col,plane,Fin.sum_univ_two,z]

theorem p131_l25 {a b c d r : ℝ} (h : a < 0) (k : 0 < b) (l : c < 0) (m : 0 < d)
    (p : 0 < r) (fit : r < min (min (-a) b) (min (-c) d)) :
    let H := fun y => Work angular (row y)
    let V := fun x => Work angular (col x)
    let C := Work angular (fun t => r • circle (-t))
    let ne := H 0 r b + V b 0 d + H d b 0 + V 0 d r + C (-π/2) 0
    let nw := V 0 r d + H d 0 a + V a d 0 + H 0 a (-r) + C (-π) (-π/2)
    let sw := H 0 (-r) a + V a 0 c + H c a 0 + V 0 c (-r) + C (-(3*π)/2) (-π)
    let se := V 0 (-r) c + H c 0 b + V b c 0 + H 0 b r + C (-(2*π)) (-(3*π)/2)
    ne = 0 ∧ nw = 0 ∧ sw = 0 ∧ se = 0 ∧
      ne+nw+sw+se = RectangleWork angular a b c d + C 0 (2*π) := by
  have u := arctan_inv_of_pos (div_pos_of_neg_of_neg h l)
  have v := arctan_inv_of_pos (div_pos k m)
  have w := arctan_inv_of_neg (div_neg_of_pos_of_neg k l)
  have t := arctan_inv_of_neg (div_neg_of_neg_of_pos h m)
  rw [inv_div] at u v w t
  simp only [(axial _ _).1,(axial _ _).2,clockwiseArc p,vortexRows l.ne,vortexRows m.ne',
    vortexColumns h.ne,vortexColumns k.ne',zero_div,arctan_zero,example_10_6_5 h k l m]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
abbrev VortexCutCancellation := @p131_l25 -- 131:24-70 The four oriented edge-and-arc sums vanish separately and their sum is the outer rectangle work plus the clockwise circle work. Axial pieces contribute zero and the quarter turns account for the inner circle.

end Lebl.BasicAnalysis2.Chapter10
