import Kinsey.TopologyOfSurfaces.Chapter11.Barycentric
import Kinsey.TopologyOfSurfaces.Chapter11.ChartIndex
import Kinsey.TopologyOfSurfaces.Chapter11.Coasts
import Kinsey.TopologyOfSurfaces.Chapter11.Passes

/-! The barycentric motion in coordinates around the center of a vertex, an
edge and a triangle: one turn, minus one turn and one turn. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Flowing
open Chapter04 Chapter05 Chapter10 Octahedra Counting Metric Set
open scoped Topology
noncomputable section

lemma sum_on {V : Type*} [Fintype V] {f : V → ℝ} (t : Finset V) (off : ∀ v, v ∉ t → f v = 0) :
    ∑ v, f v = ∑ v ∈ t, f v := (Finset.sum_subset (Finset.subset_univ _) fun v _ h => off v h).symm

lemma square_on {V : Type*} [Fintype V] {f : V → ℝ} (t : Finset V) (off : ∀ v, v ∉ t → f v = 0) :
    square f = ∑ v ∈ t, f v ^ 2 :=
  sum_on (f := fun v => f v ^ 2) t fun v h => by rw [off v h]; ring

lemma coord_le {y : Space 0} (h : ‖y‖ ≤ 1) (i : Fin 2) : |y i| ≤ 1 :=
  (PiLp.norm_apply_le y i).trans h

lemma coords_sq (y : Space 0) : ‖y‖^2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

lemma mirror_spin : spin (fun x : Rim 0 => (mirror x).val) = -1 := by
  have two : twist (mirror (m := 0)) = -1 :=
    theorem_11_4 (octahedron (0+1)) (topCount 0).symm 0
  refine (spin_comp (u := fun x : Rim 0 => x.val) continuous_subtype_val sphere_ne
    ⟨mirror,mirror.continuous⟩).trans ?_
  rw [spin_id,one_mul]; exact two

lemma mirror_zero (x : Rim 0) : (mirror x).val 0 = -x.val 0 := by
  simp [mirror,reflect,changeSigns]

lemma mirror_one (x : Rim 0) : (mirror x).val 1 = x.val 1 := by
  simp [mirror,reflect,changeSigns]

/-! ### Triangles -/

section Triangle

def faceSq (y : Space 0) : ℝ :=
  (1/3+y 0/8)^2+(1/3+y 1/8)^2+(1/3-(y 0+y 1)/8)^2

def faceMove (s : ℝ) (y : Space 0) : Space 0 :=
  !₂[8*((1/3+y 0/8)*(1+s*(1/3+y 0/8))/(1+s*faceSq y)-1/3),
    8*((1/3+y 1/8)*(1+s*(1/3+y 1/8))/(1+s*faceSq y)-1/3)]

lemma faceSq_pos (y : Space 0) : 0 ≤ faceSq y := by unfold faceSq; positivity

lemma face_bottom {s : ℝ} (hs : 0 < s) (y : Space 0) : 0 < 1+s*faceSq y := by
  have := mul_nonneg hs.le (faceSq_pos y); linarith

lemma faceMove_cont {s : ℝ} (hs : 0 < s) : Continuous (faceMove s) := by
  have a : Continuous faceSq := by unfold faceSq; fun_prop
  have b (i : Fin 2) : Continuous fun y : Space 0 =>
      8*((1/3+y i/8)*(1+s*(1/3+y i/8))/(1+s*faceSq y)-1/3) := by
    refine continuous_const.mul (Continuous.sub (Continuous.div (by fun_prop) (by fun_prop)
      fun y => (face_bottom hs y).ne') continuous_const)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact b 0
  · exact b 1

private lemma face_algebra {s p q t D : ℝ} (hs : 0 < s) (hD : 0 < D) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (near : p^2+q^2 ≤ 1) (pos : 0 < p^2+q^2)
    (hE : D = 1+s*((1/3+p/8)^2+(1/3+q/8)^2+(1/3-(p+q)/8)^2))
    (a : (1-t)*(8*((1/3+p/8)*(1+s*(1/3+p/8))/D-1/3)-p)+t*p = 0)
    (b : (1-t)*(8*((1/3+q/8)*(1+s*(1/3+q/8))/D-1/3)-q)+t*q = 0) : False := by
  have D0 := hD.ne'
  have a' : (1-t)*(8*(1/3+p/8)*(1+s*(1/3+p/8))-(8/3+p)*D)+t*p*D = 0 := by
    have : (1-t)*(8*((1/3+p/8)*(1+s*(1/3+p/8))/D-1/3)-p)+t*p =
      ((1-t)*(8*(1/3+p/8)*(1+s*(1/3+p/8))-(8/3+p)*D)+t*p*D)/D := by field_simp; ring
    rw [this] at a
    exact (div_eq_zero_iff.mp a).resolve_right D0
  have b' : (1-t)*(8*(1/3+q/8)*(1+s*(1/3+q/8))-(8/3+q)*D)+t*q*D = 0 := by
    have : (1-t)*(8*((1/3+q/8)*(1+s*(1/3+q/8))/D-1/3)-q)+t*q =
      ((1-t)*(8*(1/3+q/8)*(1+s*(1/3+q/8))-(8/3+q)*D)+t*q*D)/D := by field_simp; ring
    rw [this] at b
    exact (div_eq_zero_iff.mp b).resolve_right D0
  let E := (p^2+q^2+(p+q)^2)/64
  let Q := E/3+((p/8)^3+(q/8)^3-((p+q)/8)^3)-E^2
  have E0 : 0 < E := by
    have : 0 ≤ (p+q)^2 := sq_nonneg _
    change 0 < (p^2+q^2+(p+q)^2)/64; linarith
  have E1 : E ≤ 3/64 := by
    change (p^2+q^2+(p+q)^2)/64 ≤ _
    nlinarith [sq_nonneg (p-q)]
  have p1 : |p| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg q])
  have q1 : |q| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg p])
  obtain ⟨p2,p3⟩ := abs_le.mp p1
  obtain ⟨q2,q3⟩ := abs_le.mp q1
  have c : -(1/4*E) ≤ (p/8)^3+(q/8)^3-((p+q)/8)^3 := by
    change -(1/4*((p^2+q^2+(p+q)^2)/64)) ≤ _
    have i := mul_nonneg (sq_nonneg p) (show 0 ≤ 2+p by linarith)
    have j := mul_nonneg (sq_nonneg q) (show 0 ≤ 2+q by linarith)
    have k := mul_nonneg (sq_nonneg (p+q)) (show 0 ≤ 2-(p+q) by linarith)
    nlinarith
  have Q0 : 0 < Q := by
    change 0 < E/3+_-E^2
    nlinarith
  have key : (1-t)*(s*Q)+t*(E*D) = 0 := by
    have r : s*Q*64 = (p*(8*(1/3+p/8)*(1+s*(1/3+p/8))-(8/3+p)*D)+
        q*(8*(1/3+q/8)*(1+s*(1/3+q/8))-(8/3+q)*D)+
        (p+q)*((8*(1/3+p/8)*(1+s*(1/3+p/8))-(8/3+p)*D)+
          (8*(1/3+q/8)*(1+s*(1/3+q/8))-(8/3+q)*D))) := by
      rw [hE]; simp only [Q,E]; ring
    have : (1-t)*(s*Q)*64+t*(E*D)*64 = 0 := by
      linear_combination (1-t)*r+(2*p+q)*a'+(2*q+p)*b'+(by simp only [E]; ring :
        t*(E*D)*64-((2*p+q)*(t*p*D)+(2*q+p)*(t*q*D)) = 0)
    linarith
  rcases t0.eq_or_lt with rfl | tp
  · have := mul_pos hs Q0
    linarith
  · have i := mul_nonneg (sub_nonneg.mpr t1) (mul_pos hs Q0).le
    have j := mul_pos tp (mul_pos E0 hD)
    linarith

private lemma face_line {s : ℝ} (hs : 0 < s) {y : Space 0} (y0 : 0 < ‖y‖) (y1 : ‖y‖ ≤ 1) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : (1-t) • (faceMove s y - y) + t • y ≠ 0 := by
  intro e
  have n := coords_sq y
  refine face_algebra (p := y 0) (q := y 1) hs (face_bottom hs y) t0 t1 ?_ ?_ rfl
    (congrArg (fun z : Space 0 => z 0) e) (congrArg (fun z : Space 0 => z 1) e)
  · rw [← n]; exact pow_le_one₀ (norm_nonneg _) y1
  · rw [← n]; positivity

lemma face_moves {s : ℝ} (hs : 0 < s) {y : Space 0} (y0 : 0 < ‖y‖) (y1 : ‖y‖ < 1) : faceMove s y ≠ y :=
  fun e => face_line hs y0 y1.le (t := 0) le_rfl zero_le_one (by rw [e]; simp)

lemma face_spin {s : ℝ} (hs : 0 < s) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    spin (fun x : Rim 0 => faceMove s (r•x.val) - r•x.val) = 1 := by
  have n (x : Rim 0) : ‖r•x.val‖ = r := size x r0.le
  have c : Continuous fun x : Rim 0 => r•x.val := by fun_prop
  refine (spin_line (((faceMove_cont hs).comp c).sub c) c fun x t t0 t1 =>
    face_line hs (by rw [n]; exact r0) (by rw [n]; exact r1.le) t0 t1).trans ?_
  rw [← spin_id (m := 0)]
  exact spin_scale (c := fun _ => r) continuous_subtype_val sphere_ne continuous_const fun _ => r0

end Triangle

/-! ### Edges -/

section Edge

def edgeSq (y : Space 0) : ℝ := (1-|y 0|/4)^2/2+(y 1)^2/8+(y 0)^2/16

def edgeMove (s : ℝ) (y : Space 0) : Space 0 :=
  !₂[y 0*(1+s*(|y 0|/4))/(1+s*edgeSq y),y 1*(1+s*(1-|y 0|/4))/(1+s*edgeSq y)]

lemma edge_bottom {s : ℝ} (hs : 0 < s) (y : Space 0) : 0 < 1+s*edgeSq y := by
  have : 0 ≤ edgeSq y := by unfold edgeSq; positivity
  have := mul_nonneg hs.le this; linarith

lemma edgeMove_cont {s : ℝ} (hs : 0 < s) : Continuous (edgeMove s) := by
  have a : Continuous edgeSq := by unfold edgeSq; fun_prop
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (show Continuous fun y : Space 0 => y 0*(1+s*(|y 0|/4)) by fun_prop).div (by fun_prop)
      fun y => (edge_bottom hs y).ne'
  · exact (show Continuous fun y : Space 0 => y 1*(1+s*(1-|y 0|/4)) by fun_prop).div (by fun_prop)
      fun y => (edge_bottom hs y).ne'

lemma edge_signs {s : ℝ} (hs : 0 < s) {y : Space 0} (y1 : ‖y‖ ≤ 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ (edgeMove s y - y) 0 = -(A*y 0) ∧ (edgeMove s y - y) 1 = B*y 1 := by
  have D := edge_bottom hs y
  have a := coord_le y1 0
  have n := coords_sq y
  have n1 : ‖y‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) y1
  have a0 := abs_nonneg (y 0)
  have b := sq_abs (y 0)
  refine ⟨s*(edgeSq y-|y 0|/4)/(1+s*edgeSq y),s*(1-|y 0|/4-edgeSq y)/(1+s*edgeSq y),
    div_pos (mul_pos hs ?_) D,div_pos (mul_pos hs ?_) D,?_,?_⟩
  · unfold edgeSq
    nlinarith [sq_nonneg (y 1),sq_nonneg (y 0)]
  · unfold edgeSq
    nlinarith [sq_nonneg (y 1),sq_nonneg (y 0)]
  · change y 0*(1+s*(|y 0|/4))/(1+s*edgeSq y)-y 0 = _
    have := D.ne'
    field_simp
    ring
  · change y 1*(1+s*(1-|y 0|/4))/(1+s*edgeSq y)-y 1 = _
    have := D.ne'
    field_simp
    ring

private lemma edge_line {s : ℝ} (hs : 0 < s) {y z : Space 0} (y0 : 0 < ‖y‖) (y1 : ‖y‖ ≤ 1)
    (e0 : z 0 = -y 0) (e1 : z 1 = y 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1-t) • (edgeMove s y - y) + t • z ≠ 0 := by
  intro e
  obtain ⟨A,B,hA,hB,a,b⟩ := edge_signs hs y1
  have i : (1-t)*(edgeMove s y - y) 0 + t*z 0 = 0 := congrArg (fun z : Space 0 => z 0) e
  have j : (1-t)*(edgeMove s y - y) 1 + t*z 1 = 0 := congrArg (fun z : Space 0 => z 1) e
  rw [a,e0] at i
  rw [b,e1] at j
  have pos (C : ℝ) (hC : 0 < C) : (1-t)*C+t ≠ 0 := by
    rcases t0.eq_or_lt with rfl | h
    · simpa using hC.ne'
    · have := mul_nonneg (sub_nonneg.mpr t1) hC.le
      linarith
  have p : y 0 = 0 := (mul_eq_zero.mp (show ((1-t)*A+t)*y 0 = 0 by linarith)).resolve_left (pos A hA)
  have q : y 1 = 0 := (mul_eq_zero.mp (show ((1-t)*B+t)*y 1 = 0 by linarith)).resolve_left (pos B hB)
  have n := coords_sq y
  rw [p,q] at n
  have : 0 < ‖y‖^2 := by positivity
  rw [n] at this
  norm_num at this

lemma edge_moves {s : ℝ} (hs : 0 < s) {y : Space 0} (y0 : 0 < ‖y‖) (y1 : ‖y‖ < 1) : edgeMove s y ≠ y :=
  fun e => edge_line (z := !₂[-y 0,y 1]) hs y0 y1.le rfl rfl (t := 0) le_rfl zero_le_one (by rw [e]; simp)

lemma edge_spin {s : ℝ} (hs : 0 < s) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    spin (fun x : Rim 0 => edgeMove s (r•x.val) - r•x.val) = -1 := by
  have n (x : Rim 0) : ‖r•x.val‖ = r := size x r0.le
  have c : Continuous fun x : Rim 0 => r•x.val := by fun_prop
  have d : Continuous fun x : Rim 0 => (mirror x).val := continuous_subtype_val.comp mirror.continuous
  refine (spin_line (v := fun x => r•(mirror x).val) (((edgeMove_cont hs).comp c).sub c)
    (d.const_smul r) fun x t t0 t1 => edge_line hs (by rw [n]; exact r0) (by rw [n]; exact r1.le)
      (show r*(mirror x).val 0 = -(r*x.val 0) by rw [mirror_zero]; ring)
      (show r*(mirror x).val 1 = r*x.val 1 by rw [mirror_one]) t0 t1).trans ?_
  rw [← mirror_spin]
  exact spin_scale (c := fun _ => r) d (fun x => sphere_ne (mirror x)) continuous_const fun _ => r0

end Edge

/-! ### Vertices -/

lemma inward_spin {g : Space 0 → Space 0} (cg : Continuous g) {r : ℝ} (r0 : 0 < r)
    (short : ∀ y, ‖y‖ = r → ‖g y‖ < r) : spin (fun x : Rim 0 => g (r•x.val) - r•x.val) = 1 := by
  have n (x : Rim 0) : ‖r•x.val‖ = r := size x r0.le
  have c : Continuous fun x : Rim 0 => r•x.val := by fun_prop
  have nz (x : Rim 0) : r•x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [n]; exact r0.ne')
  have a := spin_near (u := fun x : Rim 0 => g (r•x.val) - r•x.val) (v := fun x => -(r•x.val))
    ((cg.comp c).sub c) c.neg fun x => by
      rw [norm_neg,n,sub_neg_eq_add,sub_add_cancel]
      exact short _ (n x)
  rw [a,spin_neg c nz,← spin_id (m := 0)]
  exact spin_scale (c := fun _ => r) continuous_subtype_val sphere_ne continuous_const fun _ => r0

end
end Kinsey.TopologyOfSurfaces.Chapter11.Flowing
