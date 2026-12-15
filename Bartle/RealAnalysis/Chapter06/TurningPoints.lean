import Bartle.RealAnalysis.Chapter06.Inequalities

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Real Topology Chapter05
variable {f : ℝ → ℝ} {x y a b c : ℝ} {I J : Set ℝ}

abbrev Valley (f : ℝ → ℝ) (a : ℝ) :=
  StrictAntiOn f (Iic a) ∧ StrictMonoOn f (Ici a) ∧ IsLocalMin f a ∧
  ∀ x, IsLocalExtr f x → x = a
abbrev RiseFallRise (f : ℝ → ℝ) (a b : ℝ) :=
  StrictMonoOn f (Iic a) ∧ StrictAntiOn f (Icc a b) ∧ StrictMonoOn f (Ici b) ∧
  IsLocalMax f a ∧ IsLocalMin f b ∧ ∀ x, IsLocalExtr f x → x = a ∨ x = b

theorem valleyTest (h : Differentiable ℝ f)
    (l : ∀ x < a, deriv f x < 0) (r : ∀ x > a, 0 < deriv f x) : Valley f a := by
  have L := strictAntiOn_of_deriv_neg (convex_Iic a) h.continuous.continuousOn
    (by rw [interior_Iic]; exact l)
  have R := strictMonoOn_of_deriv_pos (convex_Ici a) h.continuous.continuousOn
    (by rw [interior_Ici]; exact r)
  refine ⟨L,R,isLocalMin_of_anti_mono' self_mem_nhdsWithin self_mem_nhdsWithin
    L.antitoneOn R.monotoneOn,fun x m => ?_⟩
  have e := m.hasDerivAt_eq_zero (h x).hasDerivAt
  exact le_antisymm (le_of_not_gt fun t => (r x t).ne e.symm)
    (le_of_not_gt fun t => (l x t).ne e)

theorem doubleTest (h : Differentiable ℝ f) (p : a < b)
    (l : ∀ x < a, 0 < deriv f x) (m : ∀ x ∈ Ioo a b, deriv f x < 0)
    (r : ∀ x > b, 0 < deriv f x) : RiseFallRise f a b := by
  have L := strictMonoOn_of_deriv_pos (convex_Iic a) h.continuous.continuousOn
    (by rw [interior_Iic]; exact l)
  have M := strictAntiOn_of_deriv_neg (convex_Icc a b) h.continuous.continuousOn
    (by rw [interior_Icc]; exact m)
  have R := strictMonoOn_of_deriv_pos (convex_Ici b) h.continuous.continuousOn
    (by rw [interior_Ici]; exact r)
  refine ⟨L,M,R,isLocalMax_of_mono_anti' self_mem_nhdsWithin (Icc_mem_nhdsGE p)
    L.monotoneOn M.antitoneOn,isLocalMin_of_anti_mono' (Icc_mem_nhdsLE p) self_mem_nhdsWithin
    M.antitoneOn R.monotoneOn,fun x u => ?_⟩
  have e := u.hasDerivAt_eq_zero (h x).hasDerivAt
  rcases lt_trichotomy x a with t|t|t
  · exact False.elim ((l x t).ne e.symm)
  · exact .inl t
  rcases lt_trichotomy x b with v|v|v
  · exact False.elim ((m x ⟨t,v⟩).ne e)
  · exact .inr v
  exact False.elim ((r x v).ne e.symm)

theorem exercise_6_2_1_a : Valley (fun x => x^2-3*x+5) (3/2) := by
  have H (x : ℝ) := ((p170_l55 x).sub ((hasDerivAt_id' x).const_mul 3)).add_const 5
  apply valleyTest (fun x => (H x).differentiableAt) <;> intro x h <;> rw [(H x).deriv] <;> linarith

theorem exercise_6_2_1_b : Valley (fun x => -(3*x-4*x^2)) (3/8) := by
  have H (x : ℝ) := (((hasDerivAt_id' x).const_mul 3).sub ((p170_l55 x).const_mul 4)).neg
  apply valleyTest (fun x => (H x).differentiableAt) <;> intro x h <;> rw [(H x).deriv] <;> linarith

theorem exercise_6_2_1_c : RiseFallRise (fun x => x^3-3*x-4) (-1) 1 := by
  have H (x : ℝ) := ((p174_l11 x).sub ((hasDerivAt_id' x).const_mul 3)).sub_const 4
  apply doubleTest (fun x => (H x).differentiableAt) (by norm_num)
  · intro x h; rw [(H x).deriv]; nlinarith
  · rintro x ⟨l,r⟩; rw [(H x).deriv]; nlinarith
  intro x h; rw [(H x).deriv]; nlinarith

theorem exercise_6_2_1_d : Valley (fun x => x^4+2*x^2-4) 0 := by
  have H (x : ℝ) := ((hasDerivAt_pow 4 x).add ((p170_l55 x).const_mul 2)).sub_const 4
  apply valleyTest (fun x => (H x).differentiableAt) <;> intro x h <;> rw [(H x).deriv] <;> norm_num
  · nlinarith [mul_neg_of_neg_of_pos h (show 0 < x^2+1 by positivity)]
  nlinarith [mul_pos h (show 0 < x^2+1 by positivity)]

theorem exercise_6_2_2_a :
    let g := fun x : ℝ => x+1/x
    StrictMonoOn g (Iic (-1)) ∧ StrictAntiOn g (Ico (-1) 0) ∧
    StrictAntiOn g (Ioc 0 1) ∧ StrictMonoOn g (Ici 1) ∧
    IsLocalMax g (-1) ∧ IsLocalMin g 1 ∧ ∀ x ≠ 0, IsLocalExtr g x → x = -1 ∨ x = 1 := by
  intro g
  have H (x : ℝ) (h : x ≠ 0) : HasDerivAt g ((x^2-1)/x^2) x := by
    convert (hasDerivAt_id' x).add (exercise_6_1_1_b h) using 1 <;> first | rfl | (field_simp <;> ring)
  have L : StrictMonoOn g (Iic (-1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) (fun x hx =>
      (H x (by grind [mem_Iic])).continuousAt.continuousWithinAt)
    rw [interior_Iic]; intro x hx; change x < -1 at hx
    rw [(H _ (by linarith)).deriv]; exact div_pos (by nlinarith) (by nlinarith)
  have R : StrictMonoOn g (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx =>
      (H x (by grind [mem_Ici])).continuousAt.continuousWithinAt)
    rw [interior_Ici]; intro x hx; change 1 < x at hx
    rw [(H _ (by linarith)).deriv]; exact div_pos (by nlinarith) (by nlinarith)
  have N {s : Set ℝ} (v : Convex ℝ s) (p : ∀ x ∈ s, x ≠ 0)
      (q : interior s ⊆ Ioo (-1) 1) : StrictAntiOn g s := by
    apply strictAntiOn_of_deriv_neg v (fun x hx => (H x (p x hx)).continuousAt.continuousWithinAt)
    intro x hx
    have z := p x (interior_subset hx)
    obtain ⟨a,b⟩ := q hx
    rw [(H x z).deriv]; exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_ne_zero z)
  have M := N (convex_Ico (-1) 0) (fun _ h => h.2.ne) (by rw [interior_Ico]; grind [Set.subset_def,mem_Ioo])
  have P := N (convex_Ioc 0 1) (fun _ h => h.1.ne') (by rw [interior_Ioc]; grind [Set.subset_def,mem_Ioo])
  refine ⟨L,M,P,R,isLocalMax_of_mono_anti' self_mem_nhdsWithin (Ico_mem_nhdsGE (by norm_num))
    L.monotoneOn M.antitoneOn,isLocalMin_of_anti_mono' (Ioc_mem_nhdsLE zero_lt_one)
    self_mem_nhdsWithin P.antitoneOn R.monotoneOn,fun x hx m => ?_⟩
  have u := (div_eq_zero_iff.mp (m.hasDerivAt_eq_zero (H x hx))).resolve_right (pow_ne_zero 2 hx)
  exact or_iff_not_imp_left.mpr fun t => by
    have v : (x+1)*(x-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp v with a|a <;> grind

theorem exercise_6_2_2_b : RiseFallRise (fun x => -(x/(x^2+1))) (-1) 1 := by
  have H (x : ℝ) : HasDerivAt (fun t => -(t/(t^2+1))) ((x^2-1)/(1+x^2)^2) x := by
    rw [show x^2-1 = -(1-x^2) by ring,neg_div]
    simpa only [add_comm (1:ℝ) (_^2),Pi.neg_def] using (exercise_6_1_5_a x).neg
  apply doubleTest (fun x => (H x).differentiableAt) (by norm_num)
  · intro x h; rw [(H x).deriv]; exact div_pos (by nlinarith) (by positivity)
  · rintro x ⟨l,r⟩; rw [(H x).deriv]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  intro x h; rw [(H x).deriv]; exact div_pos (by nlinarith) (by positivity)

theorem exercise_6_2_2_c :
    let g := fun t : ℝ => √t-2*√(t+2)
    StrictMonoOn g (Ioc 0 (2/3)) ∧ StrictAntiOn g (Ici (2/3)) ∧ IsLocalMax g (2/3) ∧
      ∀ x > 0, IsLocalExtr g x → x = 2/3 := by
  intro g
  have H (x : ℝ) (p : 0 < x) :
      HasDerivAt g ((√(x+2)-2*√x)/(2*√x*√(x+2))) x := by
    convert (exercise_6_1_1_c p).sub ((((hasDerivAt_id' x).add_const 2).sqrt
      (by positivity)).const_mul 2) using 1 <;> first | rfl | (field_simp <;> ring)
  have L : StrictMonoOn g (Ioc 0 (2/3)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (by unfold g; fun_prop)
    rw [interior_Ioc]; rintro x ⟨p,q⟩; rw [(H x p).deriv]
    exact div_pos (by nlinarith [sq_sqrt p.le,sq_sqrt (show 0 ≤ x+2 by positivity),
      Real.sqrt_nonneg x,Real.sqrt_nonneg (x+2)]) (by positivity)
  have R : StrictAntiOn g (Ici (2/3)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold g; fun_prop)
    rw [interior_Ici]; intro x hx; change 2/3 < x at hx
    have p : 0 < x := by linarith
    rw [(H x p).deriv]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have e : (√(x+2))^2 < (2*√x)^2 := by nlinarith [sq_sqrt p.le,sq_sqrt (show 0 ≤ x+2 by positivity)]
    exact sub_neg.mpr (lt_of_not_ge fun h => e.not_ge (pow_le_pow_left₀ (by positivity) h 2))
  refine ⟨L,R,isLocalMax_of_mono_anti' (Ioc_mem_nhdsLE (by norm_num)) self_mem_nhdsWithin
    L.monotoneOn R.antitoneOn,fun x p m => ?_⟩
  have e := (div_eq_zero_iff.mp (m.hasDerivAt_eq_zero (H x p))).resolve_right (by positivity)
  nlinarith [sq_sqrt p.le,sq_sqrt (show 0 ≤ x+2 by positivity),congrArg (fun t : ℝ => t^2) (sub_eq_zero.mp e)]

theorem exercise_6_2_2_d :
    let g := fun t : ℝ => 2*t+1/t^2
    StrictMonoOn g (Iio 0) ∧ StrictAntiOn g (Ioc 0 1) ∧ StrictMonoOn g (Ici 1) ∧
    IsLocalMin g 1 ∧ ∀ x ≠ 0, IsLocalExtr g x → x = 1 := by
  intro g
  have H (x : ℝ) (p : x ≠ 0) : HasDerivAt g (2*(x^3-1)/x^3) x := by
    convert ((hasDerivAt_id' x).const_mul 2).add ((exercise_6_1_1_b (pow_ne_zero 2 p)).comp (h := fun t : ℝ => t^2) x
      (p170_l55 x)) using 1 <;> first | rfl | (field_simp <;> ring)
  have s := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow (R := ℝ)
  have L : StrictMonoOn g (Iio 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iio _) (fun x hx =>
      (H x (ne_of_lt hx)).continuousAt.continuousWithinAt)
    rw [interior_Iio]; intro x h; rw [(H x (ne_of_lt h)).deriv]
    have z : x^3 < 0 := by simpa using s (show x < 0 from h)
    exact div_pos_of_neg_of_neg (by linarith) z
  have M : StrictAntiOn g (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun x hx =>
      (H x hx.1.ne').continuousAt.continuousWithinAt)
    rw [interior_Ioc]; rintro x ⟨h,k⟩; rw [(H x h.ne').deriv]
    exact div_neg_of_neg_of_pos (by nlinarith [s k]) (by positivity)
  have R : StrictMonoOn g (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx =>
      (H x (by grind [mem_Ici])).continuousAt.continuousWithinAt)
    rw [interior_Ici]; intro x h; change 1 < x at h; rw [(H x (by linarith)).deriv]
    exact div_pos (by nlinarith [s h]) (by nlinarith [s h])
  refine ⟨L,M,R,isLocalMin_of_anti_mono' (Ioc_mem_nhdsLE zero_lt_one) self_mem_nhdsWithin
    M.antitoneOn R.monotoneOn,fun x hx m => s.injective ?_⟩
  have t := (div_eq_zero_iff.mp (m.hasDerivAt_eq_zero (H x hx))).resolve_right (pow_ne_zero 3 hx)
  linarith

theorem exercise_6_2_4 {n : ℕ} (p : 0 < n) (a : Fin n → ℝ) (x : ℝ) :
    IsLocalMin (fun t => ∑ i, (a i-t)^2) x ↔ x = (∑ i, a i)/n := by
  have q : (n:ℝ) ≠ 0 := by positivity
  have H : HasDerivAt (fun t => ∑ i, (a i-t)^2) (2*(n*x-∑ i, a i)) x := by
    have t := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (((hasDerivAt_id' x).const_sub (a i)).pow 2))
    convert t using 1 <;> try rfl
    simp [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib]; ring
  rw [eq_div_iff q]
  refine ⟨fun m => by linarith [m.hasDerivAt_eq_zero H],fun e => Eventually.of_forall fun y => ?_⟩
  have E : (∑ i, (a i-y)^2) - ∑ i, (a i-x)^2 = n*(y-x)^2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, (y^2-x^2-2*(y-x)*a i) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by simp [Finset.sum_sub_distrib,← Finset.mul_sum,← e]; ring
  exact sub_nonneg.mp (E.symm ▸ (show 0 ≤ (n:ℝ)*(y-x)^2 by positivity))

abbrev UpwardQuadratic := @exercise_6_2_1_a
abbrev DownwardQuadratic := @exercise_6_2_1_b
abbrev CubicTurns := @exercise_6_2_1_c
abbrev EvenQuartic := @exercise_6_2_1_d
abbrev ReciprocalTurns := @exercise_6_2_2_a
abbrev RationalTurns := @exercise_6_2_2_b
abbrev DifferenceOfRoots := @exercise_6_2_2_c
abbrev InverseSquareTurns := @exercise_6_2_2_d
abbrev LeastSquaresCenter := @exercise_6_2_4

end
end Bartle.RealAnalysis.Chapter06
