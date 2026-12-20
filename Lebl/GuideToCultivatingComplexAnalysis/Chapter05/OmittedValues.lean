import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.InverseLimits
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Density
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter02 Chapter03 Chapter04
open scoped Real
open scoped Topology
variable {f : ℂ → ℂ} {p a b : ℂ} {r : ℝ}

private def mesh : ℝ := 3 + 2*π
private def room : ℝ := 16*mesh*mesh
private def window := ball (0:ℂ) (mesh+room)
private lemma meshPos : 0 < mesh := by unfold mesh; positivity
private lemma roomPos : 0 < room := by unfold room mesh; positivity
private lemma withinWindow : ball (0:ℂ) mesh ⊆ window :=
  ball_subset_ball (le_add_of_nonneg_right roomPos.le)

-- The inverse image of the integers under cosh has bounded gaps in both
-- directions. The real coordinate only needs a one-sided intermediate value.
private lemma alongAxis (x : ℝ) :
    ∃ t : ℝ, |t-x| ≤ 3 ∧ ∃ n : ℤ, Real.cosh t = n := by
  let u := |x|
  have k : 2 ≤ Real.cosh 3 := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp 3,Real.exp_pos (-3)]
  have h : Real.cosh u + 1 ≤ Real.cosh (u+3) := by
    rw [Real.cosh_add]
    have j := mul_nonneg (Real.sinh_nonneg_iff.mpr (show 0 ≤ u from abs_nonneg x))
      (Real.sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 3))
    have m := Real.one_le_cosh u
    linarith [mul_le_mul_of_nonneg_left k (zero_le_one.trans m)]
  let n := ⌈Real.cosh u⌉
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show u ≤ u+3 by linarith)
    Real.continuous_cosh.continuousOn
    (show (n:ℝ) ∈ Icc (Real.cosh u) (Real.cosh (u+3)) from
      ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le.trans h⟩)
  obtain ⟨l,m⟩ := ht
  unfold u at l m
  rcases le_total 0 x with v|v
  · rw [abs_of_nonneg v] at l m
    exact ⟨t,abs_le.mpr ⟨by linarith,by linarith⟩,n,e⟩
  rw [abs_of_nonpos v] at l m
  exact ⟨-t,abs_le.mpr ⟨by linarith,by linarith⟩,n,by rw [Real.cosh_neg,e]⟩

private lemma coshMesh (z : ℂ) : ∃ w, dist w z ≤ mesh ∧ ∃ n : ℤ, cosh w = n := by
  obtain ⟨t,ht,n,e⟩ := alongAxis z.re
  let k := ⌊z.im/(2*π)⌋
  have u : 0 < 2*π := by positivity
  have l : (k:ℝ)*(2*π) ≤ z.im := (le_div_iff₀ u).mp (Int.floor_le _)
  have h : z.im < ((k:ℝ)+1)*(2*π) := (div_lt_iff₀ u).mp (Int.lt_floor_add_one _)
  refine ⟨(t:ℂ)+k*τ,?_,n,?_⟩
  · rw [dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [τ,sub_re,sub_im,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,
      intCast_re,intCast_im,I_re,I_im,re_ofNat,im_ofNat,mul_zero,zero_mul,sub_zero,
      zero_sub,mul_one,zero_add,add_zero,mesh]
    exact add_le_add ht (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [τ,cosh_periodic.int_mul k (t:ℂ),← ofReal_cosh,e,ofReal_intCast]

-- After normalizing the omitted values to 0 and 1, divide a logarithm
-- by its period. The new map avoids all integers, in particular ±1.
private lemma liftCosh (d : Holomorphic f window) (m : ∀ z ∈ window, f z ≠ 0 ∧ f z ≠ 1) :
    ∃ L, Holomorphic L window ∧ cosh (L 0) = log (f 0)/τ ∧
      ∀ z ∈ window, exp (cosh (L z)*τ) = f z := by
  have o : (0:ℂ) ∈ window := withinWindow (mem_ball_self meshPos)
  have s := exercise_4_3_1_a isOpen_ball
    (show StarLike window from ⟨0,o,(convex_ball _ _).starConvex o⟩)
  obtain ⟨g,D,E⟩ := corollary_4_3_4 s f d fun z hz => (m z hz).1
  let G := fun z => (g z-g 0+log (f 0))/τ
  have A : Holomorphic G window := fun z hz =>
    (((D z hz).sub_const _).add_const _).div_const _
  have e (z) (hz : z ∈ window) : exp (G z*τ) = f z := by
    unfold G; rw [div_mul_cancel₀ _ tau_ne,exp_add,exp_sub,exp_log (m 0 o).1,
      show exp (g z) = f z from E hz,show exp (g 0) = f 0 from E o,
      div_mul_cancel₀ _ (m 0 o).1]
  have N (z) (hz : z ∈ window) : G z^2-1 ≠ 0 := by
    have u : exp τ = 1 := exp_two_pi_mul_I
    intro h
    apply (m z hz).2
    rw [← e z hz]
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with l|l <;> simp [l,exp_neg,u]
  obtain ⟨v,V,Q⟩ := corollary_4_3_5 s
    (show Holomorphic (fun z => G z^2-1) window from fun z hz => ((A z hz).pow 2).sub_const _)
    N 2 (by decide)
  have P (z) (hz : z ∈ window) : (G z+v z)*(G z-v z) = 1 := by
    rw [← sq_sub_sq,Q z hz]; ring
  obtain ⟨L,H,K⟩ := corollary_4_3_4 s (fun z => G z+v z)
    (fun z hz => (A z hz).add (V z hz)) (fun z hz => left_ne_zero_of_mul_eq_one (P z hz))
  have C (z) (hz : z ∈ window) : cosh (L z) = G z := by
    have j : exp (L z) = G z+v z := K hz
    rw [cosh,exp_neg,j,inv_eq_of_mul_eq_one_right (P z hz)]
    ring
  exact ⟨L,H,by rw [C 0 o]; simp [G],fun z hz => by rw [C z hz,e z hz]⟩

private lemma smallMotion {L : ℂ → ℂ} (d : Holomorphic L window)
    (n : ∀ z ∈ window, ∀ k : ℤ, cosh (L z) ≠ k)
    {w : ℂ} (hw : w ∈ ball (0:ℂ) mesh) : ‖L w-L 0‖ ≤ 1 := by
  have b (z) (hz : z ∈ ball (0:ℂ) mesh) : ‖deriv L z‖ ≤ 16*mesh/room := by
    rw [le_div_iff₀ roomPos,mul_comm]
    refine omissionBound isOpen_ball d meshPos.le ?_ roomPos ?_
    · intro q _
      obtain ⟨x,h,k,e⟩ := coshMesh (L q)
      refine ⟨x,h,?_⟩
      rintro ⟨y,hy,rfl⟩
      exact n y hy k e
    intro x hx
    exact mem_ball.mpr (by linarith [dist_triangle x z 0,mem_closedBall.mp hx,mem_ball.mp hz])
  have H := (convex_ball (0:ℂ) mesh).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (f := L) (fun z hz => d z (withinWindow hz)) b (mem_ball_self meshPos) hw
  rw [sub_zero] at H
  apply H.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ roomPos,one_mul,room]
  exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (by linarith [meshPos])

private lemma coshBound {x y : ℂ} (u : ‖cosh x‖ ≤ 1) (v : ‖y-x‖ ≤ 1) :
    ‖cosh y‖ ≤ 3*Real.exp 1 := by
  have s : ‖sinh x‖ ≤ 2 := by
    have t := norm_sub_le (cosh x^2) 1
    rw [← sinh_sq,norm_pow,norm_pow,norm_one] at t
    nlinarith [norm_nonneg (cosh x)]
  have a := (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr v)
  have b := (norm_exp_le_exp_norm (-(y-x))).trans
    (Real.exp_le_exp.mpr (by rwa [norm_neg] : ‖-(y-x)‖ ≤ 1))
  have c : ‖cosh (y-x)‖ ≤ Real.exp 1 := by
    rw [cosh,norm_div,Complex.norm_two]
    linarith [norm_add_le (exp (y-x)) (exp (-(y-x)))]
  have d : ‖sinh (y-x)‖ ≤ Real.exp 1 := by
    rw [sinh,norm_div,Complex.norm_two]
    linarith [norm_sub_le (exp (y-x)) (exp (-(y-x)))]
  rw [show y = x+(y-x) by abel,cosh_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  linarith [mul_le_mul u c (norm_nonneg _) zero_le_one,
    mul_le_mul s d (norm_nonneg _) (by norm_num)]

private def cap (a b : ℂ) := Real.exp (3*Real.exp 1*‖τ‖)*‖b-a‖+‖a‖
private def normalized (a b y : ℂ) := (y-a)/(b-a)
private def nearSecond (a b : ℂ) := {y | ‖log (normalized a b y)/τ‖ < 1}

private lemma nearMem (h : a ≠ b) : nearSecond a b ∈ 𝓝 b := by
  have e : normalized a b b = 1 := div_self (sub_ne_zero.mpr h.symm)
  have d : ContinuousAt (normalized a b) b := by unfold normalized; fun_prop
  have c := (continuousAt_clog (show normalized a b b ∈ slitPlane by rw [e]; simp)).comp d
  exact (c.div_const τ).norm.eventually (gt_mem_nhds (by
    simp [Function.comp_apply,e] : ‖(log ∘ normalized a b) b/τ‖ < 1))

private lemma windowBound (h : a ≠ b) (d : Holomorphic f window)
    (m : ∀ z ∈ window, f z ≠ a ∧ f z ≠ b) (u : f 0 ∈ nearSecond a b)
    {w : ℂ} (v : ‖w‖ < mesh) : ‖f w‖ ≤ cap a b := by
  have t := sub_ne_zero.mpr h.symm
  let F := fun z => normalized a b (f z)
  have A : Holomorphic F window := fun z hz => ((d z hz).sub_const _).div_const _
  have M (z) (hz : z ∈ window) : F z ≠ 0 ∧ F z ≠ 1 :=
    ⟨div_ne_zero (sub_ne_zero.mpr (m _ hz).1) t,fun e => (m _ hz).2 (by
      have j : f z-a = b-a := (div_eq_one_iff_eq t).mp e
      simpa only [sub_add_cancel] using congrArg (· + a) j)⟩
  obtain ⟨L,D,E,Q⟩ := liftCosh A M
  have n (z) (hz : z ∈ window) (k : ℤ) : cosh (L z) ≠ k := by
    intro l
    apply (M _ hz).2
    rw [← Q z hz,l,τ,exp_int_mul_two_pi_mul_I]
  have i := mem_ball_zero_iff.mpr v
  have B := coshBound (x := L 0) (by rw [E]; exact le_of_lt u) (smallMotion D n i)
  have H : ‖F w‖ ≤ Real.exp (3*Real.exp 1*‖τ‖) := by
    rw [← Q _ (withinWindow i)]
    apply (norm_exp_le_exp_norm _).trans
    rw [Real.exp_le_exp,norm_mul]
    exact mul_le_mul_of_nonneg_right B (norm_nonneg _)
  have e : f w = F w*(b-a)+a := by unfold F normalized; rw [div_mul_cancel₀ _ t,sub_add_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right H (norm_nonneg _)) le_rfl

theorem p130_l08 (d : Differentiable ℂ f) (n : ¬∃ z, ∀ x, f x = z) :
    ((range f)ᶜ).Subsingleton := by
  intro a ha b hb
  by_contra h
  obtain ⟨_,u,x,rfl⟩ := mem_closure_iff_nhds.mp (exercise_5_2_22 d n b) _ (nearMem h)
  apply n
  refine boundedConstant d (M := cap a b) fun y => ?_
  let F := fun w => f (x+(y-x)*w)
  have A : Holomorphic F window := fun w _ =>
    (d _).comp w ((differentiableAt_fun_id.const_mul _).const_add _)
  have M (w) (_ : w ∈ window) : F w ≠ a ∧ F w ≠ b :=
    ⟨fun e => ha ⟨_,e⟩,fun e => hb ⟨_,e⟩⟩
  simpa [F] using windowBound h A M (by simpa [F] using u)
    (w := 1) (by rw [norm_one,mesh]; linarith [Real.pi_pos])
abbrev LittlePicard := @p130_l08

private lemma boundedRims (h : a ≠ b) (e : Essential f p) (hr : 0 < r)
    (d : Holomorphic f (ball p r \ {p})) (m : ∀ z ∈ ball p r \ {p}, f z ≠ a ∧ f z ≠ b)
    {δ : ℝ} (l : 0 < δ) : ∃ s : ℝ, 0 < s ∧ s < δ ∧ ∀ y ∈ sphere p s, ‖f y‖ ≤ cap a b := by
  let R := mesh+room
  have pos : 0 < min δ (r/Real.exp R) := lt_min l (div_pos hr (Real.exp_pos _))
  obtain ⟨_,u,x,⟨hx,hp⟩,rfl⟩ := mem_closure_iff_nhds.mp (theorem_5_2_7 e pos b) _ (nearMem h)
  have i := lt_min_iff.mp (mem_ball.mp hx)
  have v := sub_ne_zero.mpr (show x ≠ p from hp)
  refine ⟨dist x p,dist_pos.mpr (show x ≠ p from hp),i.1,?_⟩
  let g := fun z => p+(x-p)*exp z
  have S (z) (hz : z ∈ window) : g z ∈ ball p r \ {p} := by
    have t : ‖z‖ < R := mem_ball_zero_iff.mp hz
    refine ⟨?_,fun h₀ => mul_ne_zero v (exp_ne_zero z)
      (add_left_cancel ((show g z = p from h₀).trans (add_zero p).symm))⟩
    unfold g; rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr t.le))
      dist_nonneg).trans_lt ((lt_div_iff₀ (Real.exp_pos _)).mp i.2)
  have D : Holomorphic (f ∘ g) window :=
    fun z hz => (d _ (S z hz)).comp z (show DifferentiableAt ℂ g z by unfold g; fun_prop)
  intro y hy
  let q := (y-p)/(x-p)
  have N : ‖q‖ = 1 := by
    unfold q; rw [norm_div,← dist_eq_norm,← dist_eq_norm,mem_sphere.mp hy,div_self (dist_pos.mpr hp).ne']
  have E : exp (arg q*I) = q := by simpa [N] using norm_mul_exp_arg_mul_I q
  have Y : g (arg q*I) = y := by unfold g; rw [E]; unfold q; rw [mul_div_cancel₀ _ v]; abel
  rw [← Y]
  exact windowBound h D (fun z hz => m _ (S z hz)) (by simpa [g] using u)
    (w := arg q*I) (by
      rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,mesh]
      linarith [abs_arg_le_pi q,Real.pi_pos])

theorem p129_l19 (e : Essential f p) (hr : 0 < r) :
    ((f '' (ball p r \ {p}))ᶜ).Subsingleton := by
  intro a ha b hb
  by_contra h
  obtain ⟨R,k,D⟩ := discOfIso e.1
  let t := min R r
  have l : 0 < t := lt_min k hr
  have d : Holomorphic f (ball p t \ {p}) :=
    fun z hz => D z ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩
  have m (z) (hz : z ∈ ball p t \ {p}) : f z ≠ a ∧ f z ≠ b := by
    have u : z ∈ ball p r \ {p} := ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩
    exact ⟨fun v => ha ⟨z,u,v⟩,fun v => hb ⟨z,u,v⟩⟩
  obtain ⟨s,pos,st,B⟩ := boundedRims h e l d m l
  apply e.2.1
  refine (boundedExtension e.1).mp ⟨cap a b,?_⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p pos),self_mem_nhdsWithin] with z hz nz
  obtain ⟨u,j,uz,C⟩ := boundedRims h e l d m (dist_pos.mpr (show z ≠ p from nz))
  let A := ball p s ∩ (closedBall p u)ᶜ
  have K : closure A ⊆ ball p t \ {p} := by
    intro y hy
    refine ⟨closedBall_subset_ball st (closure_ball_subset_closedBall
      (closure_mono inter_subset_left hy)),?_⟩
    intro eq
    have e₀ : y = p := eq
    subst y
    obtain ⟨x,hx,hA⟩ := mem_closure_iff_nhds.mp hy _ (ball_mem_nhds p j)
    exact hA.2 (ball_subset_closedBall hx)
  have H : DifferentiableOn ℂ f (closure A) := fun y hy => (d y (K hy)).differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    H.diffContOnCl ?_ (subset_closure (show z ∈ A from ⟨hz,not_le.mpr uz⟩))
  intro y hy
  have v := frontier_inter_subset (ball p s) (closedBall p u)ᶜ hy
  rw [frontier_ball _ pos.ne',frontier_compl,frontier_closedBall _ j.ne'] at v
  exact v.elim (fun i => B y i.1) (fun i => C y i.2)
abbrev GreatPicard := @p129_l19

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
