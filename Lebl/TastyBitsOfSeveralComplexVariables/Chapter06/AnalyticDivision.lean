import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Contour

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Metric Chapter01 Polynomial Function
open scoped Topology
variable {k n : ℕ} {f : Space n × ℂ → ℂ}

lemma universal_deg (c : Space k) : (universal c).degree = k :=
  (degree_eq_iff_natDegree_eq ((universal_distinguished k).2.2.1 c trivial).1.ne_zero).mpr
    ((universal_distinguished k).2.2.1 c trivial).2

lemma universal_eval_diff (k : ℕ) :
    Differentiable ℂ (fun x : Space k × ℂ => (universal x.1).eval x.2) := by
  apply differentiableOn_univ.mp
  simpa using weier_diff (universal_distinguished k) univ

lemma divided_diff (j : Fin k) :
    Differentiable ℂ (fun x : Space k × ℂ => dividedCoeff k (universal x.1) j x.2) := by
  unfold dividedCoeff
  apply Differentiable.fun_sum
  intro i hi
  by_cases v : j.val < i
  · simp only [if_pos v]
    refine Differentiable.mul ?_ (by fun_prop)
    rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).eq_or_lt with e|a
    · subst i
      have h (x : Space k × ℂ) : (universal x.1).coeff k = 1 := by
        obtain ⟨m,d⟩ := (universal_distinguished k).2.2.1 x.1 trivial
        exact (congrArg (universal x.1).coeff d.symm).trans (by rw [coeff_natDegree,m.leadingCoeff])
      simp only [h]; fun_prop
    · rw [show (fun x : Space k × ℂ => (universal x.1).coeff i) = fun x => x.1 ⟨i,a⟩ from
        funext fun x => universal_coeff x.1 ⟨i,a⟩]
      fun_prop
  · simp only [if_neg v]; fun_prop

-- The coefficients of the divisor are independent parameters. In particular
-- this division result can be used before knowing the prepared polynomial.
private lemma quotient_diff {V : Set (Space n × Space k)} {r : ℝ} (rp : 0 < r)
    (A : (Space n × Space k) × ℂ → ℂ)
    (d : ∀ x ∈ V, ∀ t ∈ sphere (0:ℂ) r, ∀ᶠ y in 𝓝 (x,t), DifferentiableAt ℂ A y) :
    DifferentiableOn ℂ (fun y : (Space n × Space k) × ℂ => contour r fun t => A (y.1,t)/(t-y.2))
      (V ×ˢ ball 0 r) := by
  rintro ⟨x,w⟩ ⟨a,mw⟩
  apply DifferentiableAt.differentiableWithinAt
  refine contour_diff (E := (Space n × Space k) × ℂ) (x := (x,w)) (G := fun y => A (y.1.1,y.2)/(y.2-y.1.2)) rp fun t l => ?_
  let L (y : ((Space n × Space k) × ℂ) × ℂ) := (y.1.1,y.2)
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  have c : Continuous (fun y : ((Space n × Space k) × ℂ) × ℂ => y.2-y.1.2) := by fun_prop
  have ne : t-w ≠ 0 := sub_ne_zero.mpr fun e => (mem_ball.mp mw).ne (e ▸ mem_sphere.mp l)
  filter_upwards [(dl.continuous.continuousAt (x := ((x,w),t))).eventually (d x a t l),
    (c.continuousAt (x := ((x,w),t))).eventually_ne ne] with y hy ny
  simp only [div_eq_mul_inv]
  exact (hy.comp y (f := L) (dl y)).mul ((show DifferentiableAt ℂ (fun z : ((Space n × Space k) × ℂ) × ℂ => z.2-z.1.2) y by fun_prop).inv ny)

set_option maxHeartbeats 800000 in
theorem p175_l19 (k : ℕ) (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y) :
    ∃ (V : Set (Space n × Space k)) (r : ℝ) (Q : (Space n × Space k) × ℂ → ℂ)
      (R : Space n × Space k → Space k), IsOpen V ∧ (0,0) ∈ V ∧ 0 < r ∧
      DifferentiableOn ℂ Q (V ×ˢ ball 0 r) ∧ DifferentiableOn ℂ R V ∧
      ∀ x ∈ V, (∀ t ∈ (universal x.2).roots, t ∈ ball (0:ℂ) r) ∧
        ∀ w ∈ ball (0:ℂ) r, f (x.1,w) =
          Q (x,w) * (universal x.2).eval w + (low (R x)).eval w := by
  obtain ⟨b,bp,s⟩ := Metric.mem_nhds_iff.mp h
  let r := b/2
  have rp : 0 < r := half_pos bp
  let V := ball (0:Space n) r ×ˢ interior {c : Space k |
    ∀ t ∈ (universal c).roots, t ∈ ball (0:ℂ) r}
  have o : IsOpen V := isOpen_ball.prod isOpen_interior
  have m : ((0,0) : Space n × Space k) ∈ V :=
    ⟨mem_ball_self rp,mem_interior_iff_mem_nhds.mpr (p170_l18 (universal_distinguished k) rp)⟩
  have roots (x : Space n × Space k) (a : x ∈ V) :
      ∀ t ∈ (universal x.2).roots, t ∈ ball (0:ℂ) r := interior_subset a.2
  have nz (x) (a : x ∈ V) (t) (l : t ∈ sphere (0:ℂ) r) : (universal x.2).eval t ≠ 0 :=
    fun e => (mem_ball.mp (roots x a t ((mem_roots
      ((universal_distinguished k).2.2.1 _ trivial).1.ne_zero).mpr e))).ne (mem_sphere.mp l)
  have inside (x) (a : x ∈ V) (t) (l : t ∈ closedBall (0:ℂ) r) : (x.1,t) ∈ ball (0:Space n × ℂ) b := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((mem_ball.mp a.1).trans (half_lt_self bp))
      ((mem_closedBall.mp l).trans_lt (half_lt_self bp))
  let A (y : (Space n × Space k) × ℂ) := f (y.1.1,y.2) / (universal y.1.2).eval y.2
  have d (x) (a : x ∈ V) (t) (l : t ∈ sphere (0:ℂ) r) :
      ∀ᶠ y in 𝓝 (x,t), DifferentiableAt ℂ A y := by
    let F (y : (Space n × Space k) × ℂ) := (y.1.1,y.2)
    let G (y : (Space n × Space k) × ℂ) := (y.1.2,y.2)
    have df : Differentiable ℂ F := by unfold F; fun_prop
    have dg := (universal_eval_diff k).comp (show Differentiable ℂ G by unfold G; fun_prop)
    filter_upwards [(df.continuous.continuousAt (x := (x,t))).preimage_mem_nhds
      (isOpen_ball.mem_nhds (inside x a _ (sphere_subset_closedBall l))),
      (dg.continuous.continuousAt (x := (x,t))).eventually_ne (nz _ a _ l)] with y hy ny
    unfold A; simp only [div_eq_mul_inv]
    exact ((show DifferentiableAt ℂ f (F y) from s hy).comp y (df y)).mul ((dg y).inv ny)
  let Q (y : (Space n × Space k) × ℂ) := contour r fun t => A (y.1,t)/(t-y.2)
  let R (x : Space n × Space k) : Space k :=
    fun j => contour r fun t => A (x,t) * dividedCoeff k (universal x.2) j t
  refine ⟨V,r,Q,R,o,m,rp,?_,?_,fun x a => ⟨roots _ a,fun w l => ?_⟩⟩
  · exact quotient_diff rp A d
  · refine differentiableOn_pi.mpr fun j x a => DifferentiableAt.differentiableWithinAt ?_
    refine contour_diff (E := Space n × Space k) (x := x) (G := fun y => A y * dividedCoeff k (universal y.1.2) j y.2) rp fun t l => ?_
    filter_upwards [d x a t l] with y hy
    exact hy.mul ((divided_diff j).differentiableAt.comp y (f := fun y : (Space n × Space k) × ℂ => (y.1.2,y.2)) (by fun_prop))
  · have z (t) (ht : t ∈ closedBall (0:ℂ) r) : DifferentiableAt ℂ (fun u => f (x.1,u)) t :=
      (show DifferentiableAt ℂ f (x.1,t) from s (inside _ a _ ht)).comp t (f := fun u => (x.1,u)) (by fun_prop)
    refine p175_l33 (f := fun u => f (x.1,u)) rp ⟨fun t ht =>
      (z t (ball_subset_closedBall ht)).differentiableWithinAt,?_⟩ _
      ((universal_distinguished k).2.2.1 _ trivial).2 (nz _ a) l
    rw [closure_ball _ rp.ne']
    exact fun t ht => (z t ht).continuousAt.continuousWithinAt
abbrev DivisionWithFreeCoefficients := @p175_l19

variable {U : Set (Space n)} {P : Space n → ℂ[X]}

theorem theorem_6_2_5 (p : definition_6_2_2 U k P)
    (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y) :
    ∃ (V : Set (Space n × ℂ)) (q : Space n × ℂ → ℂ) (R : Space n → ℂ[X]),
      Chapter00.Domain V ∧ 0 ∈ V ∧ V ⊆ U ×ˢ univ ∧ DifferentiableOn ℂ q V ∧
      (∀ x ∈ U, (R x).degree < k) ∧ (∀ i, DifferentiableOn ℂ (fun y => (R y.1).coeff i) V) ∧
      ∀ y ∈ V, f y = q y * (P y.1).eval y.2 + (R y.1).eval y.2 := by
  obtain ⟨W,r,Q,B,o,m,rp,d,b,e⟩ := p175_l19 k h
  let c (x : Space n) : Space k := fun i => (P x).coeff i.val
  let A (x : Space n) := (x,c x)
  have z : c 0 = 0 := by
    funext i
    simp [c,p.2.2.2.1,coeff_X_pow,i.isLt.ne,i.isLt.ne']
  have t : DifferentiableOn ℂ A U :=
    differentiableOn_id.prodMk (differentiableOn_pi.mpr fun i => p.2.2.2.2 _ i.isLt)
  let S := U ∩ A ⁻¹' W
  have l : S ∈ 𝓝 0 := (t.continuousOn.isOpen_inter_preimage p.1 o).mem_nhds
    ⟨p.2.1,by simpa [A,z] using m⟩
  obtain ⟨s,sp,g⟩ := Metric.mem_nhds_iff.mp l
  let V := ball (0 : Space n) s ×ˢ ball (0:ℂ) r
  have tv : DifferentiableOn ℂ (fun y : Space n × ℂ => A y.1) V :=
    t.comp differentiableOn_fst (fun _ a => (g a.1).1)
  refine ⟨V,fun y => Q (A y.1,y.2),fun x => low (B (A x)),
    ⟨isOpen_ball.prod isOpen_ball,(isConnected_ball sp).prod (isConnected_ball rp)⟩,
    ⟨mem_ball_self sp,mem_ball_self rp⟩,fun _ a => ⟨(g a.1).1,trivial⟩,
    d.comp (tv.prodMk differentiableOn_snd) (fun _ a => ⟨(g a.1).2,a.2⟩),
    fun _ _ => low_degree _,?_,?_⟩
  · intro i
    by_cases hi : i < k
    · exact (differentiableOn_pi.mp (b.comp tv (fun _ a => (g a.1).2)) ⟨i,hi⟩).congr
        fun _ _ => low_coeff _ ⟨i,hi⟩
    · exact (differentiableOn_const (0:ℂ)).congr fun _ _ =>
        (degree_lt_iff_coeff_zero _ _).mp (low_degree _) _ (le_of_not_gt hi)
  · rintro ⟨x,w⟩ ⟨a,l⟩
    obtain ⟨mon,deg⟩ := p.2.2.1 x (g a).1
    have u : universal (A x).2 = P x := universal_of_monic _ mon deg
    have j := (e (A x) (g a).2).2 w l
    rw [u] at j
    exact j
abbrev AnalyticDivision := @theorem_6_2_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
