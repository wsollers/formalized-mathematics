import Lebl.BasicAnalysis2.Chapter09.Circle

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Matrix

def square (t : ℝ) : E 2 :=
  if t ≤ 1 then plane t 0 else if t ≤ 2 then plane 1 (t-1)
  else if t ≤ 3 then plane (3-t) 1 else plane 0 (4-t)

theorem squareSides :
    EqOn square (fun t => plane t 0) (Icc 0 1) ∧
    EqOn square (fun t => plane 1 (t-1)) (Icc 1 2) ∧
    EqOn square (fun t => plane (3-t) 1) (Icc 2 3) ∧
    EqOn square (fun t => plane 0 (4-t)) (Icc 3 4) := by
  refine ⟨fun t ht => if_pos ht.2,?_,?_,?_⟩ <;> intro t ht <;>
    rcases ht.1.eq_or_lt with e|e
  · subst t; norm_num [square]
  · simp [square,e.not_ge,ht.2]
  · subst t; norm_num [square]
  · simp [square,show ¬t ≤ 1 by linarith,e.not_ge,ht.2]
  · subst t; norm_num [square]
  · simp [square,show ¬t ≤ 1 by linarith,show ¬t ≤ 2 by linarith,e.not_ge]

private theorem sideVelocity {a b : ℝ} {γ : ℝ → E 2} {v : E 2}
    (k : EqOn square γ (Icc a b)) (d : ∀ t, HasDerivAt γ v t) :
    Velocity square (fun _ => v) a b :=
  ⟨fun t ht => (d t).hasDerivWithinAt.congr_of_mem (fun _ h => k h) ht,continuousOn_const⟩

theorem p071_l54 :
    Velocity square (fun _ => plane 1 0) 0 1 ∧ Velocity square (fun _ => plane 0 1) 1 2 ∧
    Velocity square (fun _ => plane (-1) 0) 2 3 ∧ Velocity square (fun _ => plane 0 (-1)) 3 4 := by
  refine ⟨sideVelocity squareSides.1 ?_,sideVelocity squareSides.2.1 ?_,sideVelocity squareSides.2.2.1 ?_,
    sideVelocity squareSides.2.2.2 ?_⟩ <;> intro t <;> rw [← hasDerivWithinAt_univ,vectorWithin] <;>
    intro i <;> fin_cases i <;> apply HasDerivAt.hasDerivWithinAt
  · exact hasDerivAt_id' _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (hasDerivAt_id' _).sub_const _
  · exact (hasDerivAt_id' _).const_sub _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (hasDerivAt_id' _).const_sub _
abbrev SquareVelocities := p071_l54 -- 71:52-55 The four successive closed edges have the positive horizontal, positive vertical and opposite unit velocities.

theorem p071_l55 : ∀ t ∈ ({1,2,3} : Set ℝ), ¬DifferentiableAt ℝ square t := by
  have k {a b c : ℝ} {u v : E 2} (i : a < b) (j : b < c)
      (l : Velocity square (fun _ => u) a b) (r : Velocity square (fun _ => v) b c)
      (e : u 0 ≠ v 0) : ¬DifferentiableAt ℝ square b := by
    intro h
    have D {x y : ℝ} {v : E 2} (p : x < y) (m : b ∈ Icc x y)
        (w : Velocity square (fun _ => v) x y) : deriv square b = v :=
      (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc p _ m)).symm.trans
        ((w.1 _ m).derivWithin (uniqueDiffOn_Icc p _ m))
    exact e (congrArg (fun z : E 2 => z 0)
      ((D i (right_mem_Icc.mpr i.le) l).symm.trans (D j (left_mem_Icc.mpr j.le) r)))
  intro t ht
  simp at ht
  rcases ht with rfl|rfl|rfl
  · exact k zero_lt_one (by norm_num) p071_l54.1 p071_l54.2.1 (by norm_num [plane])
  · exact k (by norm_num) (by norm_num) p071_l54.2.1 p071_l54.2.2.1 (by norm_num [plane])
  exact k (by norm_num) (by norm_num) p071_l54.2.2.1 p071_l54.2.2.2 (by norm_num [plane])
abbrev SquareInteriorCorners := p071_l55 -- 71:55-56 Uniqueness on each side excludes a common derivative at every interior vertex.

theorem example_9_2_2 : Pieces square 0 4 ∧ ClosedPath square 0 4 ∧ InjOn square (Ico 0 4) := by
  have k {a b : ℝ} {x y : ℝ} (i : a < b) (v : Velocity square (fun _ => plane x y) a b)
      (z : x ≠ 0 ∨ y ≠ 0) : Pieces square a b := by
    apply Regular.pieces
    refine ⟨i,_,v,fun _ _ e => ?_⟩
    rcases z with h|h
    · exact h (congrArg (fun z : E 2 => z 0) e)
    exact h (congrArg (fun z : E 2 => z 1) e)
  refine ⟨(((k zero_lt_one p071_l54.1 (by norm_num)).join
    (k (by norm_num) p071_l54.2.1 (by norm_num))).join
    (k (by norm_num) p071_l54.2.2.1 (by norm_num))).join
    (k (by norm_num) p071_l54.2.2.2 (by norm_num)),by norm_num [ClosedPath,p071_l37,square],?_⟩
  intro s hs t ht e
  have x := congrArg (fun z : E 2 => z 0) e
  have y := congrArg (fun z : E 2 => z 1) e
  simp only [square,apply_ite (fun z : E 2 => z 0),apply_ite (fun z : E 2 => z 1)] at x y
  simp [plane] at x y
  simp only [mem_Ico] at hs ht
  grind
abbrev CounterclockwiseSquare := example_9_2_2 -- 71:40-72:8 Four regular affine pieces give a closed parametrization, injective until its return.

theorem exercise_9_2_7_a : length square 0 4 = 4 := by
  have k {a b x y : ℝ} (p : a ≤ b) (j : Velocity square (fun _ => plane x y) a b)
      (e : x^2+y^2 = 1) : length square a b = b-a := by
    have v : ‖plane x y‖^2 = 1 := by
      simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,plane] using e
    have w : ‖plane x y‖ = 1 := by nlinarith [norm_nonneg (plane x y)]
    rw [p079_l99 p j,(example_5_1_11 p _).2,w,one_mul]
  have i := p074_l73 example_9_2_2.1
    (alongOn (continuousOn_const (s := (univ : Set (E 2))) (c := (1:ℝ)))) (fun _ _ => mem_univ _)
  have s (x y : ℝ) (l : x ∈ Icc (0:ℝ) 4) (r : y ∈ Icc (0:ℝ) 4) :
      length square 0 y = length square 0 x + length square x y := exercise_5_2_8 i (by norm_num) l r
  rw [s 3 4 (by norm_num) (by norm_num),s 2 3 (by norm_num) (by norm_num),
    s 1 2 (by norm_num) (by norm_num),k zero_le_one p071_l54.1 (by norm_num),
    k (by norm_num) p071_l54.2.1 (by norm_num),k (by norm_num) p071_l54.2.2.1 (by norm_num),
    k (by norm_num) p071_l54.2.2.2 (by norm_num)]
  norm_num
abbrev SquareLength := exercise_9_2_7_a -- 81:18-20 Direct integration on the specified four edges gives length four.

def elbow (t : ℝ) := if t < 0 then plane (t^2) 0 else plane 0 (t^2)
def elbowV (t : ℝ) := plane (2*min t 0) (2*max t 0)

theorem example_9_2_3 : (∀ t, HasDerivAt elbow (elbowV t) t) ∧ Continuous elbowV ∧
    elbowV 0 = 0 ∧ range elbow = {z | ∃ u : ℝ, 0 ≤ u ∧ (z = plane u 0 ∨ z = plane 0 u)} := by
  have l (t) (h : t ≤ (0:ℝ)) : HasDerivWithinAt elbow (elbowV t) (Iic 0) t := by
    have j : HasDerivAt (fun x => plane (x^2) 0) (elbowV t) t := by
      rw [← hasDerivWithinAt_univ,vectorWithin]
      intro i; fin_cases i
      · simpa [elbowV,min_eq_left h,plane] using! ((hasDerivAt_id' t).pow 2).hasDerivWithinAt (s := univ)
      simpa [elbowV,max_eq_right h,plane] using (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt (s := univ)
    apply j.hasDerivWithinAt.congr_of_mem _ h
    intro x hx
    rcases (show x ≤ 0 from hx).eq_or_lt with e|e
    · subst x; simp [elbow]
    exact if_pos e
  have r (t) (h : (0:ℝ) ≤ t) : HasDerivWithinAt elbow (elbowV t) (Ici 0) t := by
    have j : HasDerivAt (fun x => plane 0 (x^2)) (elbowV t) t := by
      rw [← hasDerivWithinAt_univ,vectorWithin]
      intro i; fin_cases i
      · simpa [elbowV,min_eq_right h,plane] using (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt (s := univ)
      simpa [elbowV,max_eq_left h,plane] using! ((hasDerivAt_id' t).pow 2).hasDerivWithinAt (s := univ)
    exact j.hasDerivWithinAt.congr_of_mem (fun _ hx => if_neg (not_lt.mpr hx)) h
  refine ⟨?_,?_,by ext i; fin_cases i <;> simp [elbowV,plane],?_⟩
  · intro t
    rcases lt_trichotomy t 0 with h|rfl|h
    · exact (l t h.le).hasDerivAt (ge_mem_nhds h)
    · exact ((l 0 le_rfl).union (r 0 le_rfl)).hasDerivAt
        (Filter.mem_of_superset Filter.univ_mem fun x _ => le_total x 0)
    exact (r t h.le).hasDerivAt (le_mem_nhds h)
  · rw [← continuousOn_univ,continuousCoords]
    intro i; fin_cases i <;> simp [elbowV,plane] <;> fun_prop
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t^2,sq_nonneg t,by unfold elbow; split <;> simp⟩
  rintro ⟨u,hu,rfl|rfl⟩
  · rcases hu.eq_or_lt with h|h
    · subst u; exact ⟨0,by simp [elbow]⟩
    exact ⟨-Real.sqrt u,by simp [elbow,Real.sqrt_pos.2 h,Real.sq_sqrt hu]⟩
  exact ⟨Real.sqrt u,by simp [elbow,not_lt.mpr (Real.sqrt_nonneg _),Real.sq_sqrt hu]⟩
abbrev StoppedRightAngle := example_9_2_3 -- 72:16-39 A globally C¹ but stopped parametrization has the union of the two nonnegative axes as its image.

end Lebl.BasicAnalysis2.Chapter09
