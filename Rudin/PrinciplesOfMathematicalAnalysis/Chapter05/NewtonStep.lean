import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.FixedPoints

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Function
variable {r δ M : ℝ}

noncomputable def exercise_5_25_step (f F : ℝ → ℝ) (t : ℝ) := t - f t/F t
noncomputable abbrev NewtonTangentIntercept := @exercise_5_25_step

theorem exercise_5_25_root (hab : a < b) (ha : f a < 0) (hb : 0 < f b)
    (h : ContinuousOn f (Icc a b)) (d : ∀ t ∈ Ioo a b, HasDerivAt f (F t) t)
    (p : ∀ t ∈ Ioo a b, 0 < F t) :
    ∃! r, r ∈ Ioo a b ∧ f r = 0 := by
  obtain ⟨r,hr,e⟩ := (theorem_4_23 hab.le h).1 (show 0 ∈ Ioo (f a) (f b) from ⟨ha,hb⟩)
  have H := strictMonoOn_of_deriv_pos (convex_Icc a b) h (by
    rw [interior_Icc]
    intro x hx
    rw [(d x hx).deriv]
    exact p x hx)
  exact ⟨r,⟨hr,e⟩,fun x hx => H.injOn (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hr)
    (hx.2.trans e.symm)⟩
noncomputable abbrev NewtonUniqueInteriorRoot := @exercise_5_25_root

theorem exercise_5_25_a (h : F x ≠ 0) :
    f x + F x*(exercise_5_25_step f F x-x) = 0 ∧
    (IsFixedPt (exercise_5_25_step f F) x ↔ f x = 0) := by
  unfold IsFixedPt exercise_5_25_step
  constructor
  · field_simp; ring
  simp [div_eq_zero_iff,h]
noncomputable abbrev TangentInterceptAndFixedPoint := @exercise_5_25_a

theorem exercise_5_25_c (hr : f r = 0) (hx : r < x)
    (h : ∀ t ∈ Icc r x, HasDerivAt f (F t) t)
    (k : ∀ t ∈ Icc r x, HasDerivAt F (G t) t) (p : 0 < F x) :
    ∃ t ∈ Ioo r x, exercise_5_25_step f F x-r = G t/(2*F x)*(x-r)^2 := by
  let C := (F x*(x-r)-f x)/(x-r)^2
  let P := fun t => f t+(r-t)*F t+(r-t)^2*C
  have D (t : ℝ) (ht : t ∈ Icc r x) : HasDerivAt P ((r-t)*(G t-2*C)) t := by
    have A := (hasDerivAt_id' t).const_sub r
    convert! (((h t ht).add (A.mul (k t ht))).add ((A.pow 2).mul_const C)) using 1
    ring
  have E : P r = P x := by
    simp [P,C,hr]
    have := sub_pos.mpr hx
    field_simp
    ring
  obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_zero (f' := fun t => (r-t)*(G t-2*C)) hx
    (fun t ht => (D t ht).continuousAt.continuousWithinAt) E (fun t ht => D t (Ioo_subset_Icc_self ht))
  have T := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr ht.1.ne))
  refine ⟨t,ht,?_⟩
  rw [T]
  unfold exercise_5_25_step C
  have := sub_pos.mpr hx
  field_simp
  ring
noncomputable abbrev ExactNewtonError := @exercise_5_25_c

theorem helper_newton_linear :
    let u := fun t : ℝ => t
    let v := fun _ : ℝ => (1:ℝ)
    let z := fun n : ℕ => (exercise_5_25_step u v)^[n] (1/2)
    u (-1) < 0 ∧ 0 < u 1 ∧ u 0 = 0 ∧ (∀ t, HasDerivAt u (v t) t ∧ HasDerivAt v 0 t) ∧
      z 1 = 0 ∧ z 2 = z 1 ∧ ¬z 2 < z 1 := by
  intro u v z
  refine ⟨by norm_num [u],by norm_num [u],rfl,fun t => ⟨hasDerivAt_id' t,hasDerivAt_const t 1⟩,?_⟩
  norm_num [z,iterate_succ_apply',u,v,exercise_5_25_step]
noncomputable abbrev LinearNewtonIterationStopsImmediately := @helper_newton_linear

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
