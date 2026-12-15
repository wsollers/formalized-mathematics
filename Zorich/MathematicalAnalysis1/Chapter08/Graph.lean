import Zorich.MathematicalAnalysis1.Chapter08.Extrema
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Multiset.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics Metric
open scoped RealInnerProductSpace
variable {m n : ℕ} {f : Point m → ℝ} {x : Point m} {G : Set (Point m)}

-- 489:67-490:6 Graph as a set of base-height pairs, working also in arbitrary dimension.
def p489_l67 (G : Set (Point m)) (f : Point m → ℝ) := {p : Point m × ℝ | p.1 ∈ G ∧ p.2 = f p.1}

-- 490:7-15 The graph lift is continuous and bijective with inverse projection.
theorem p490_l07 (h : ContinuousOn f G) : ContinuousOn (fun x => (x,f x)) G ∧
    BijOn (fun x => (x,f x)) G (p489_l67 G f) ∧ LeftInvOn Prod.fst (fun x => (x,f x)) G := by
  exact ⟨continuousOn_id.prodMk h,⟨fun x hx => ⟨hx,rfl⟩,fun a _ b _ e => congrArg Prod.fst e,
    fun p hp => ⟨p.1,hp.1,Prod.ext rfl hp.2.symm⟩⟩,fun _ _ => rfl⟩

-- 490:16-30 Lift every continuous path, including coordinate lines varying a single coordinate.
theorem p490_l16 {I : Set ℝ} {c : ℝ → Point m} (hf : ContinuousOn f G) (hc : ContinuousOn c I) (h : MapsTo c I G) :
    ContinuousOn (fun t => (c t,f (c t))) I ∧ MapsTo (fun t => (c t,f (c t))) I (p489_l67 G f) :=
  ⟨hc.prodMk (hf.comp hc h),fun t ht => ⟨h ht,rfl⟩⟩

-- 490:37-491:23 Differentiability iff a unique affine plane through the graph point approximates the height to first order.
theorem p490_l37 : DifferentiableAt ℝ f x ↔ ∃! D : Point m →L[ℝ] ℝ,
    (fun y => f y - (f x+D (y-x))) =o[𝓝 x] (fun y => y-x) := by
  simp only [← sub_sub,← hasFDerivAt_iff_isLittleO]
  exact ⟨fun ⟨D,h⟩ => ⟨D,h,fun _ k => k.unique h⟩,fun h => h.exists⟩

-- 491:25-43 The vector (gradient,−1) is perpendicular precisely to the tangent displacements.
theorem p491_l25 (h : DifferentiableAt ℝ f x) (v : Point m) (w : ℝ) :
    ⟪gradient f x,v⟫ + (-1:ℝ)*w = 0 ↔ w = fderiv ℝ f x v := by rw [inner_gradient_left]; constructor <;> intro <;> linarith

-- 491:44-47 A zero tangent map gives the horizontal hyperplane and vertical normal.
theorem p491_l44 (h : fderiv ℝ f x = 0) : gradient f x = 0 ∧ ∀ z, f x+fderiv ℝ f x (z-x) = f x := by
  simp [gradient,h]

-- 491:48-492:4 Panels a and c have opposite strict signs off zero; b has opposite signs along the two axes.
theorem figure_8_1 (a b t : ℝ) (h : a ≠ 0 ∨ b ≠ 0) (ht : t ≠ 0) :
    0 < a^2+b^2 ∧ -t^2+(0:ℝ)^2 < 0 ∧ 0 < -(0:ℝ)^2+t^2 ∧ -a^2-b^2 < 0 := by
  rcases h with h|h <;> repeat' first | constructor | nlinarith [sq_pos_of_ne_zero h,sq_pos_of_ne_zero ht]

-- 492:6-30 Every graph velocity satisfies the normal equation and its entire affine line lies in the tangent plane.
theorem p492_l06 {c : ℝ → Point m} {v : Point m} (hc : HasDerivAt c v 0) (hf : DifferentiableAt ℝ f (c 0)) :
    ∀ t : ℝ, f (c 0)+t*deriv (f ∘ c) 0 = f (c 0) + fderiv ℝ f (c 0) (t • v) := by
  intro t; rw [(hf.hasFDerivAt.comp_hasDerivAt 0 hc).deriv,map_smul]; rfl

-- 492:31-493:19 Normal kernel equals all graph velocities, witnessed by lifting an affine line; no coordinates enter the characterization.
theorem figure_8_2 (h : DifferentiableAt ℝ f x) (v : Point m) (w : ℝ) : w = fderiv ℝ f x v ↔
    ∃ c : ℝ → Point m, c 0 = x ∧ HasDerivAt c v 0 ∧ HasDerivAt (f ∘ c) w 0 := by
  constructor
  · rintro rfl; refine ⟨chord x v,by simp [chord],chord_deriv _ _ _,?_⟩
    exact (show HasFDerivAt f (fderiv ℝ f x) (chord x v 0) by simpa [chord] using h.hasFDerivAt).comp_hasDerivAt _ (chord_deriv _ _ _)
  · rintro ⟨c,rfl,d,e⟩; exact e.unique (h.hasFDerivAt.comp_hasDerivAt _ d)

-- 493:20-494:9 General m-dimensional tangent graph in m+1 dimensions, height determined by the m horizontal coordinates and the listed normal.
theorem p493_l20 (h : DifferentiableAt ℝ f x) (y : Point m) :
    f x + fderiv ℝ f x (y-x) = f x + ∑ i, partialAt f i x * (y i - x i) := by
  rw [(proposition_8_2_2 (s := univ) univ_mem h.hasFDerivAt.hasFDerivWithinAt).2]; rfl

-- 494:11-13 Cut the nonnegative horizontal ray. A C¹ upper sheet can split from the zero sheet beyond the cut.
theorem exercise_8_4_1_a : ∃ G : Set (ℝ × ℝ), ∃ f : ℝ × ℝ → ℝ, IsOpen G ∧ IsPathConnected G ∧
    ContDiffOn ℝ 1 f G ∧ (∀ z ∈ G, HasDerivAt (fun t => f (z.1,t)) 0 z.2) ∧
    (1,1) ∈ G ∧ (1,-1) ∈ G ∧ f (1,1) ≠ f (1,-1) := by
  let S := {z : ℝ × ℝ | z.1 < 0 ∨ z.2 ≠ 0}
  let g := fun x : ℝ => x*|x|+x^2
  let f := fun z : ℝ × ℝ => if 0 < z.2 then g z.1 else 0
  have o : IsOpen S := (isOpen_lt continuous_fst continuous_const).union (isOpen_ne_fun continuous_snd continuous_const)
  have star : StarConvex ℝ ((-1,0):ℝ × ℝ) S := by
    intro z hz a b ha hb e
    change a*(-1)+b*z.1 < 0 ∨ a*0+b*z.2 ≠ 0
    by_cases t : b=0
    · left;rw [t];linarith
    rcases hz with u|u
    · left; nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hb (Ne.symm t)) u]
    right;simpa using mul_ne_zero t u
  have d (x : ℝ) := ((exercise_8_3_6_e_obstruction.1 x).1).add ((hasDerivAt_id' x).pow 2)
  have cd : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (d x).differentiableAt,?_⟩
    have v : deriv g = fun x => 2*|x| + 2*x := by funext x;simpa [g,Pi.add_def,Pi.pow_def] using (d x).deriv
    rw [v];fun_prop
  have loc (z : ℝ × ℝ) (hz : z ∈ S) : ∃ h : ℝ → ℝ, ContDiff ℝ 1 h ∧ f =ᶠ[𝓝 z] fun p => h p.1 := by
    rcases hz with k|k
    · refine ⟨fun _ => 0,contDiff_const,?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds k)] with p hp
      have l : p.1 < 0 := hp
      simp [f,g,abs_of_neg l,sq]
    rcases k.lt_or_gt with l|l
    · refine ⟨fun _ => 0,contDiff_const,?_⟩
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (gt_mem_nhds l)] with p hp
      simp [f,not_lt.mpr (show p.2 < 0 from hp).le]
    refine ⟨g,cd,?_⟩
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (lt_mem_nhds l)] with p hp
    exact if_pos hp
  refine ⟨S,f,o,star.isPathConnected (.inl (by norm_num)),?_,?_,by norm_num [S],by norm_num [S],by norm_num [f,g]⟩
  · intro z hz; obtain ⟨u,h,k⟩ := loc z hz
    exact ((h.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq k).contDiffWithinAt
  intro z hz; obtain ⟨u,_,k⟩ := loc z hz
  have l : Tendsto (fun t => (z.1,t)) (𝓝 z.2) (𝓝 z) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hasDerivAt_const z.2 (u z.1)).congr_of_eventuallyEq (k.comp_tendsto l)

-- 494:14-15 Open connected vertical sections suffice to make the value independent of the second variable.
theorem exercise_8_4_1_b (G : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (a : ℝ) (ho : IsOpen {b | (a,b) ∈ G})
    (hc : IsPreconnected {b | (a,b) ∈ G}) (d : ∀ b, (a,b) ∈ G → HasDerivAt (f a) 0 b)
    {u v} (hu : (a,u) ∈ G) (hv : (a,v) ∈ G) : f a u = f a v :=
  ho.is_const_of_deriv_eq_zero hc (fun b hb => (d b hb).differentiableAt.differentiableWithinAt)
    (fun b hb => (d b hb).deriv) hu hv

def crossed (x y : ℝ) := x*y*((x^2-y^2)/(x^2+y^2))

-- 494:16-27 The inner y derivative on the x-axis is x, whereas the inner x derivative on the y-axis is −y; the mixed derivatives are 1 and −1.
theorem exercise_8_4_2_a : HasDerivAt (fun x => deriv (crossed x) 0) 1 0 ∧
    HasDerivAt (fun y => deriv (fun x => crossed x y) 0) (-1) 0 ∧ (1:ℝ) ≠ -1 := by
  have e (x : ℝ) : HasDerivAt (crossed x) x 0 := by
    by_cases h : x = 0
    · subst x; unfold crossed; simpa using (hasDerivAt_const (0:ℝ) (0:ℝ))
    let d := (hasDerivAt_id' (0:ℝ)).pow 2
    convert! ((hasDerivAt_id' (0:ℝ)).const_mul x).mul ((d.const_sub (x^2)).div (d.const_add (x^2)) (by simp [h])) using 1
    simp [h]
  have a : (fun x => deriv (crossed x) 0) = id := funext fun x => (e x).deriv
  have b : (fun y => deriv (fun x => crossed x y) 0) = fun y => -y := by
    funext y
    rw [show (fun x => crossed x y) = fun x => -crossed y x by funext x; unfold crossed; rw [add_comm (y^2),← neg_sub (x^2) (y^2)]; ring]
    exact (e y).neg.deriv
  rw [a,b]; exact ⟨hasDerivAt_id _,(hasDerivAt_id' _).neg,by norm_num⟩

-- 494:28-42 Keep the first side fixed. The limit of the rectangle quotient in the second side
-- is a difference quotient of the other first derivative, still within the same closed bound.
theorem exercise_8_4_2_b (i j : Fin m) (d : ∀ᶠ y in 𝓝 x,
    HasLineDerivAt ℝ f (partialAt f i y) y (p447_l32 i) ∧
    HasLineDerivAt ℝ f (partialAt f j y) y (p447_l32 j) ∧
    HasLineDerivAt ℝ (partialAt f i) (p477_l45 f j i y) y (p447_l32 j))
    (c : ContinuousAt (p477_l45 f j i) x) :
    HasLineDerivAt ℝ (partialAt f j) (p477_l45 f j i x) x (p447_l32 i) ∧ p477_l45 f i j x=p477_l45 f j i x := by
  suffices h : HasLineDerivAt ℝ (partialAt f j) (p477_l45 f j i x) x (p447_l32 i) from ⟨h,h.lineDeriv⟩
  rw [hasLineDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (d.and (c.preimage_mem_nhds (ball_mem_nhds _ (half_pos he))))
  have small : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a|<r/2 ∧ a≠0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) (half_pos hr)),self_mem_nhdsWithin] with a h k
    exact ⟨by simpa [Real.dist_eq] using mem_ball.mp h,k⟩
  filter_upwards [small] with a ha
  let y := x+a • p447_l32 i
  have yn : y ∈ ball x r := by simpa [y,dist_eq_norm,norm_smul,p447_l32] using ha.1.trans (half_lt_self hr)
  have h := (((H yn).1.2.1.tendsto_slope_zero.sub d.self_of_nhds.2.1.tendsto_slope_zero).const_smul a⁻¹).dist
    (tendsto_const_nhds (x := p477_l45 f j i x))
  refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self he)
  filter_upwards [small] with b hb
  have near (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    H (show x+s • (a • p447_l32 i)+t • (b • p447_l32 j) ∈ ball x r by
      rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
      apply (norm_add_le _ _).trans_lt
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg ht.1]
      have un (l : Fin m) : ‖p447_l32 l‖=1 := by simp [p447_l32]
      rw [un,un,mul_one,mul_one]
      linarith [mul_le_of_le_one_left (abs_nonneg a) hs.2,mul_le_of_le_one_left (abs_nonneg b) ht.2,ha.1,hb.1])
  obtain ⟨s,hs,t,ht,e⟩ := p478_l48 (x:=x) (f:=f) i j a b (fun s u t v =>
    ⟨(near s u t v).1.1,(near s u t v).1.2.2⟩)
  have k := mem_ball.mp (near s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)).2
  refine le_trans (le_of_eq ?_) k.le
  congr 1
  simp only [y,smul_eq_mul]
  field_simp [ha.2,hb.2]
  linear_combination e

-- 494:43-60 Trace of the ordered second derivatives in the Cartesian frame.
def p494_l43 (f : Point m → ℝ) (x : Point m) := ∑ i, p477_l45 f i i x

-- 494:61-63 C² partials and zero coordinate Laplacian throughout G.
def p494_l61 (G : Set (Point m)) (f : Point m → ℝ) := p479_l63 G 2 f ∧ ∀ x ∈ G, p494_l43 f x = 0

-- 495:4-18 In dimension six the printed exponent is two. Each coordinate contributes two to the trace.
theorem exercise_8_4_3_a_obstruction : (-(2-(6:ℝ))/2 = 2) ∧
    (∀ x : Point 6, p494_l43 (fun z => ‖z‖^2) x = 12) ∧
    ¬ p494_l61 ({0}ᶜ : Set (Point 6)) (fun z => ‖z‖^2) := by
  have one (i : Fin 6) : partialAt (fun z : Point 6 => ‖z‖^2) i = fun z => 2*z i := by
    funext z
    simpa [p447_l32,two_smul,two_mul,EuclideanSpace.inner_single_right,partialAt,definition_8_2_2] using
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.hasLineDerivAt (p447_l32 i)).lineDeriv
  have two (i : Fin 6) (x : Point 6) : p477_l45 (fun z => ‖z‖^2) i i x = 2 := by
    unfold p477_l45
    rw [one]
    unfold partialAt; simpa [p447_l32,definition_8_2_2] using (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).const_mul 2).hasLineDerivAt (p447_l32 i)).lineDeriv
  have all (x : Point 6) : p494_l43 (fun z => ‖z‖^2) x = 12 := by
    unfold p494_l43; simp_rw [two]; norm_num
  refine ⟨by norm_num,all,fun h => ?_⟩
  have n : p447_l32 (0 : Fin 6) ≠ 0 := (EuclideanSpace.basisFun (Fin 6) ℝ).orthonormal.ne_zero _
  linarith [all (p447_l32 0),h.2 _ n]

-- 495:4-18 The corrected radial function is the power (2−m)/2 of the squared norm.
theorem exercise_8_4_3_a_corrected (hm : 2<m) :
    p494_l61 ({0}ᶜ : Set (Point m)) (fun x => (‖x‖^2)^((2-(m:ℝ))/2)) := by
  let p := (2-(m:ℝ))/2
  let R := fun x : Point m => ‖x‖^2
  let F := fun x : Point m => R x ^ p
  have nz (x : Point m) (h : x≠0) : R x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have sq (x : Point m) (i : Fin m) : HasLineDerivAt ℝ R (2*x i) x (p447_l32 i) := by
    simpa [p447_l32,two_smul,two_mul,EuclideanSpace.inner_single_right,partialAt,definition_8_2_2] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.hasLineDerivAt (p447_l32 i)
  have power (x : Point m) (h : x≠0) (i : Fin m) (a : ℝ) :
      HasLineDerivAt ℝ (fun z => R z ^ a) (2*x i*a*R x^(a-1)) x (p447_l32 i) := by
    have u := sq x i
    unfold HasLineDerivAt at u ⊢
    simpa only [zero_smul,add_zero] using u.rpow_const (p:=a) (Or.inl (by simpa using nz x h))
  change p494_l61 _ F
  refine ⟨smoothWords isOpen_compl_singleton (fun x h => (contDiffAt_id.norm_sq ℝ).rpow_const_of_ne (nz x h)),?_⟩
  intro x hx
  have diag (i : Fin m) : p477_l45 F i i x=2*p*R x^(p-1)+4*p*(p-1)*R x^(p-1-1)*(x i)^2 := by
    have e : partialAt F i =ᶠ[𝓝 x] (fun z => 2*z i*p*R z^(p-1)) :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) (fun z h => (power z h i p).lineDeriv)
    change lineDeriv ℝ (partialAt F i) x (p447_l32 i) = _
    rw [e.lineDeriv_eq (𝕜:=ℝ) (v:=p447_l32 i)]
    have l : HasLineDerivAt ℝ (fun z : Point m => z i) 1 x (p447_l32 i) := by
      simpa [p447_l32] using (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 x i).hasLineDerivAt (p447_l32 i)
    have u := power x hx i (p-1)
    apply HasLineDerivAt.lineDeriv
    unfold HasLineDerivAt at l u ⊢
    convert! ((l.const_mul 2).mul_const p).mul u using 1
    simp only [zero_smul,add_zero];ring
  unfold p494_l43; simp_rw [diag]
  rw [Finset.sum_add_distrib,← Finset.mul_sum _ (fun i => (x i)^2) _,← EuclideanSpace.real_norm_sq_eq,
    Real.rpow_sub_one (nz x hx) (p-1),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (m:ℝ)*(2*p*R x^(p-1))+4*p*(p-1)*(R x^(p-1)/R x)*R x=0
  have u := nz x hx
  unfold p;field_simp;ring

private lemma gaussTrace (c d : ℝ) (x : Point m) : let G := fun y : Point m => c * Real.exp (d*‖y‖^2)
    p494_l43 G x = ((m:ℝ)*(2*d)+(2*d)^2*‖x‖^2)*G x := by
  intro G
  have axis (y : Point m) (i : Fin m) : HasLineDerivAt ℝ G (2*d*y i*G y) y (p447_l32 i) := by
    have h : HasLineDerivAt ℝ (fun z : Point m => ‖z‖^2) (2*y i) y (p447_l32 i) := by
      simpa [p447_l32,two_smul,two_mul,EuclideanSpace.inner_single_right,partialAt,definition_8_2_2] using
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt.hasLineDerivAt (p447_l32 i)
    unfold HasLineDerivAt at *
    convert! ((h.const_mul d).exp.const_mul c) using 1
    simp only [zero_smul,add_zero,G]; ring
  have diag (i : Fin m) : p477_l45 G i i x=(2*d+(2*d)^2*(x i)^2)*G x := by
    have e : partialAt G i = fun y => 2*d*y i*G y := funext fun y => (axis y i).lineDeriv
    unfold p477_l45; rw [e]
    have q : HasLineDerivAt ℝ (fun y : Point m => y i) 1 x (p447_l32 i) := by
      simpa [p447_l32] using (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).hasLineDerivAt (p447_l32 i)
    have u := axis x i
    apply HasLineDerivAt.lineDeriv
    unfold HasLineDerivAt at *
    convert! (q.const_mul (2*d)).mul u using 1
    simp only [zero_smul,add_zero];ring
  unfold p494_l43; simp_rw [diag]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum _ (fun i => (x i)^2) _,← EuclideanSpace.real_norm_sq_eq]
  simp [nsmul_eq_mul]

-- 495:19-42 Differentiate the normalized Gaussian at positive time. Both sides have the same logarithmic factor.
theorem exercise_8_4_3_b (x : Point m) (a t : ℝ) (ha : a≠0) (ht : 0<t) :
    let K := fun u : ℝ => fun y : Point m => (1/(2*a*√(Real.pi*u))^m)*Real.exp (-‖y‖^2/(4*a^2*u))
    HasDerivAt (fun u => K u x) (a^2*p494_l43 (K t) x) t := by
  intro K
  let D := fun u : ℝ => 2*a*√(Real.pi*u)
  have pos := mul_pos Real.pi_pos ht
  have dn : D t≠0 := by unfold D; positivity
  have d : HasDerivAt D (D t/(2*t)) t := by
    have e := Real.sq_sqrt pos.le
    convert! (((hasDerivAt_id' t).const_mul Real.pi).sqrt pos.ne').const_mul (2*a) using 1
    unfold D; rw [mul_one,← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [congrArg (fun r => a*r) e]
  have powD (n : ℕ) : HasDerivAt (fun u => D u^n) ((n:ℝ)*D t^n/(2*t)) t := by
    induction n with
    | zero => simpa using hasDerivAt_const t (1:ℝ)
    | succ n ih => simp_rw [pow_succ]; convert! ih.mul d using 1; push_cast; ring
  have l := (hasDerivAt_const t (1:ℝ)).div (powD m) (pow_ne_zero _ dn)
  have r := ((hasDerivAt_const t (-‖x‖^2)).div ((hasDerivAt_id' t).const_mul (4*a^2)) (by positivity)).exp
  have eq : K t = fun y => (1/D t^m)*Real.exp ((-1/(4*a^2*t))*‖y‖^2) := by
    funext y; dsimp [K,D];congr 2;ring
  rw [eq,gaussTrace]
  convert! l.mul r using 1
  simp only [Pi.div_apply]; rw [show -1/(4*a^2*t)*‖x‖^2= -‖x‖^2/(4*a^2*t) by ring]
  field_simp;ring

-- 495:43-51 Total order, factorial product and coordinate monomial.
def p495_l43 (a : Fin m → ℕ) (x : Point m) := (∑ i, a i, ∏ i, (a i).factorial, ∏ i, x i ^ a i)

-- 495:52-69 Finite multinomial expansion indexed by nonnegative exponent tuples of fixed sum.
theorem exercise_8_4_4_a (x : Point m) (k : ℕ) : (∑ i, x i)^k = ∑ a ∈ Finset.univ.piAntidiag k,
    (Nat.multinomial Finset.univ a : ℝ) * ∏ i, x i ^ a i := Finset.sum_pow_eq_sum_piAntidiag _ _ _

section MultiIndex
open AddMonoidAlgebra
variable {h : Point m}

-- 496:4-7 A representative ordering of the multiset containing aᵢ copies of i.
def p496_l04 (a : Fin m → ℕ) (f : Point m → ℝ) :=
  p478_l04 f (∑ i, a i • ({i} : Multiset (Fin m))).toList

-- The evaluation depends only on the multiset. Multiplication by a basis element
-- adds one letter; the multinomial expansion then collects all equal words at once.
private lemma collectWords (ho : IsOpen G) (hf : p479_l63 G n f) (hx : x∈G) (h : Point m) :
    jet h f n x = ∑ a ∈ Finset.univ.piAntidiag n, (Nat.multinomial Finset.univ a : ℝ)*
      p496_l04 a f x * ∏ i, h i ^ a i := by
  let A := AddMonoidAlgebra ℝ (Multiset (Fin m))
  let L := fun w : List (Fin m) => AddMonoidAlgebra.liftNC (AddMonoidHom.id ℝ)
    (fun s : Multiplicative (Multiset (Fin m)) => p478_l04 f (s.toAdd+(w:Multiset (Fin m))).toList x)
  let X := fun i : Fin m => (AddMonoidAlgebra.single ({i} : Multiset (Fin m)) (h i) : A)
  have put (i : Fin m) (w : List (Fin m)) (Q : A) : L w (X i*Q)=h i*L (i::w) Q := by
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b u v => rw [mul_add,map_add,map_add,u,v,mul_add]
    | single v c =>
      have e : ({i}:Multiset (Fin m))+v+(w:Multiset (Fin m))=v+((i::w):Multiset (Fin m)) := by
        rw [add_comm _ v,add_assoc] <;> rfl
      have eq : X i * AddMonoidAlgebra.single v c = AddMonoidAlgebra.single ({i}+v) (h i*c) :=
        AddMonoidAlgebra.single_mul_single _ _ _ _
      rw [eq]
      simp only [L,X,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.liftNC_single,
        AddMonoidHom.id_apply,toAdd_ofAdd,e,mul_assoc]
  have power (k : ℕ) (w : List (Fin m)) (b : w.length+k≤n) :
      L w ((∑ i, X i)^k)=jet h (p478_l04 f w) k x := by
    induction k generalizing w with
    | zero =>
      have p : (w : Multiset (Fin m)).toList.Perm w := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
      have t := proposition_8_4_1 ho hf p (by rw [p.length_eq];omega) hx
      simpa [L,AddMonoidAlgebra.one_def,jet] using t
    | succ k ih =>
      rw [pow_succ',Finset.sum_mul,map_sum,jet]
      apply Finset.sum_congr rfl; intro i _
      rw [put,ih (i::w) (by simp;omega)] <;> rfl
  have u := power n [] (by simp)
  rw [Finset.sum_pow_eq_sum_piAntidiag,map_sum] at u
  refine u.symm.trans ?_
  apply Finset.sum_congr rfl; intro a _
  simp only [X,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.prod_single,AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_mul_single,zero_add,L,AddMonoidAlgebra.liftNC_single,AddMonoidHom.id_apply,
    toAdd_ofAdd,Multiset.coe_nil,add_zero,p496_l04]
  ring

-- 496:4-16 Sum over all length-n words, not a sum constraint on the letters themselves.
theorem exercise_8_4_4_b_corrected (ho : IsOpen G) (hf : p479_l63 G n f) (hx : x∈G) (h : Point m) :
    jet h f n x = ∑ a ∈ Finset.univ.piAntidiag n, ((n.factorial:ℝ)/(∏ i, ((a i).factorial:ℝ)))*
      p496_l04 a f x * ∏ i, h i ^ a i := by
  rw [collectWords ho hf hx]
  apply Finset.sum_congr rfl; intro a ha
  have k := Nat.multinomial_spec Finset.univ a
  rw [(Finset.mem_piAntidiag.mp ha).1] at k
  have d : (Nat.multinomial Finset.univ a : ℝ) = (n.factorial:ℝ)/(∏ i, ((a i).factorial:ℝ)) := by
    rw [eq_div_iff (by positivity),mul_comm];exact_mod_cast k
  rw [d]

-- 496:10-11 With one differentiation in two variables there are two words, but no pair of positive indices sums to one.
theorem exercise_8_4_4_b_obstruction : Fintype.card (Fin 1 → Fin 2)=2 ∧ ¬ (∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i+j=1) := by
  constructor
  · simp
  · rintro ⟨i,j,u,v,w⟩;omega

def multiTerm (f : Point m → ℝ) (h : Point m) (k : ℕ) (x : Point m) :=
  ∑ a ∈ Finset.univ.piAntidiag k, (1/(∏ i, ((a i).factorial:ℝ))) * p496_l04 a f x * ∏ i, h i ^ a i

private lemma groupedJet (ho : IsOpen G) (hf : p479_l63 G n f) (hx : x∈G) (h : Point m) :
    jet h f n x / (n.factorial:ℝ) = multiTerm f h n x := by
  rw [exercise_8_4_4_b_corrected ho hf hx,Finset.sum_div]
  apply Finset.sum_congr rfl;intro a _
  have u : (n.factorial:ℝ)≠0 := by positivity
  field_simp

private lemma groupedBase (ho : IsOpen G) (hf : p479_l63 G (n+1) f) (hx : x∈G) (h : Point m) :
    taylorWithinEval (f ∘ chord x h) n (Icc 0 1) 0 1=∑ k ∈ Finset.range (n+1), multiTerm f h k x := by
  rw [endpointJets ho hx hf]
  refine Finset.sum_congr rfl fun k hk => groupedJet ho ?_ hx h
  have u := (Finset.mem_range.mp hk).le
  exact ⟨fun w b => hf.1 _ (b.trans u),fun w b => hf.2 _ (b.trans_le u)⟩

-- 496:17-28 The same intermediate parameter serves every multi-index of order n+1.
theorem exercise_8_4_4_c (ho : IsOpen G) (hf : p479_l63 G (n+1) f) (hs : MapsTo (chord x h) (Icc 0 1) G) :
    ∃ t ∈ Ioo (0:ℝ) 1, f (x+h)=(∑ k ∈ Finset.range (n+1), multiTerm f h k x)+multiTerm f h (n+1) (chord x h t) := by
  obtain ⟨t,b,e⟩ := p482_l11 ho hf hs
  have hx : x∈G := by simpa [chord] using hs (left_mem_Icc.mpr zero_le_one)
  rw [groupedBase ho hf hx,groupedJet ho hf (hs (Ioo_subset_Icc_self b))] at e
  exact ⟨t,b,by linarith⟩

-- 496:29-30 Group the order-n+1 contraction inside the integral. The remaining factorial ratio is n+1.
theorem exercise_8_4_4_d (ho : IsOpen G) (hf : p479_l63 G (n+1) f) (hs : MapsTo (chord x h) (Icc 0 1) G) :
    f (x+h)-(∑ k ∈ Finset.range (n+1), multiTerm f h k x)=
      ∫ t in (0:ℝ)..1, ((n:ℝ)+1)*(1-t)^n * multiTerm f h (n+1) (chord x h t) := by
  have hx : x∈G := by simpa [chord] using hs (left_mem_Icc.mpr zero_le_one)
  rw [← groupedBase ho hf hx,theorem_8_4_4 ho hf hs]
  apply intervalIntegral.integral_congr;intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only; rw [← groupedJet ho hf (hs ht),Nat.factorial_succ]
  push_cast;field_simp

end MultiIndex

abbrev MultiIndexPartial := @p496_l04
abbrev MultinomialContraction := @exercise_8_4_4_b_corrected
abbrev InvalidIndexSum := @exercise_8_4_4_b_obstruction
abbrev GroupedLagrange := @exercise_8_4_4_c
abbrev GroupedIntegral := @exercise_8_4_4_d
abbrev OneContinuousMixedPartial := @exercise_8_4_2_b
abbrev HarmonicRadialPower := @exercise_8_4_3_a_corrected
abbrev SplitVerticalFibres := @exercise_8_4_1_a
abbrev GraphPatch := @p489_l67
abbrev GraphCoordinates := @p490_l07
abbrev LiftedCurves := @p490_l16
abbrev DifferentialTangentGraph := @p490_l37
abbrev GraphNormal := @p491_l25
abbrev HorizontalTangent := @p491_l44
abbrev GraphPositions := @figure_8_1
abbrev TangentLineInPlane := @p492_l06
abbrev GraphVelocities := @figure_8_2
abbrev TangentHyperplane := @p493_l20
abbrev ConnectedFibres := @exercise_8_4_1_b
abbrev ReversedPartials := @exercise_8_4_2_a
abbrev CoordinateLaplacian := @p494_l43
abbrev HarmonicOnDomain := @p494_l61
abbrev PrintedRadialFactor := @exercise_8_4_3_a_obstruction
abbrev HeatKernelEquation := @exercise_8_4_3_b
abbrev MultiIndexData := @p495_l43
abbrev MultinomialExpansion := @exercise_8_4_4_a

end
end Zorich.MathematicalAnalysis1.Chapter08
