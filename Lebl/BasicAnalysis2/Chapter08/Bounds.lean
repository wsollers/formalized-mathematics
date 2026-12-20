import Lebl.BasicAnalysis2.Chapter08.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Metric Real
open scoped Topology RealInnerProductSpace

theorem normSquarePlane (z : E 2) : ‖z‖^2 = z 0^2+z 1^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem p022_l53 (n : ℕ) (hn : 0 < n) :
    (∀ x, HasDerivAt (fun t : ℝ => sin (n*t)) (n*cos (n*x)) x) ∧
    IsGreatest ((fun t : ℝ => |sin (n*t)|) '' Icc 0 (2*π)) 1 ∧
    IsGreatest ((fun t : ℝ => |n*cos (n*t)|) '' Icc 0 (2*π)) (n:ℝ) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (0:ℝ) < n := by linarith
  refine ⟨fun x => by simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (n:ℝ)).sin,
    ⟨⟨π/2/n,⟨by positivity,(div_le_iff₀ h').mpr (by nlinarith [pi_pos])⟩,?_⟩,?_⟩,
    ⟨⟨0,by simp [pi_pos.le],by simp⟩,?_⟩⟩
  · dsimp only; rw [mul_div_cancel₀ _ h'.ne',sin_pi_div_two,abs_one]
  · rintro _ ⟨t,_,rfl⟩; exact abs_sin_le_one _
  · rintro _ ⟨t,_,rfl⟩
    dsimp only; rw [abs_mul,abs_of_pos h']
    exact mul_le_of_le_one_right h'.le (abs_cos_le_one _)
abbrev FrequencyNorms := p022_l53 -- 22:51-54 On one full period the wave attains unit height and its derivative attains the frequency.

theorem p022_l54 (M : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ x ∈ Icc (0:ℝ) (2*π), |f x| ≤ 1) ∧
      ∃ x ∈ Icc (0:ℝ) (2*π), M < |deriv f x| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max M 0)
  have h : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hn)
  obtain ⟨d,_,⟨x,hx,e⟩,_⟩ := p022_l53 n h
  exact ⟨fun t => sin (n*t),by fun_prop,fun _ _ => abs_sin_le_one _,x,hx,
    by dsimp only at e; rw [(d x).deriv,e]; exact lt_of_le_of_lt (le_max_left _ _) hn⟩
abbrev UnboundedUniformDifferentiation := p022_l54 -- 22:52-55 No uniform constant bounds differentiation in the supremum norm, even on smooth inputs.

theorem hasPlaneDerivative {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => plane (f s) (g s)) (plane a b) t := by
  rw [hasDerivAt_iff_hasFDerivAt,vectorDerivative]
  intro i
  fin_cases i
  · exact hf
  · exact hg

def oscillation (z : E 2) := ‖z‖^2 * sin ((‖z‖^2)⁻¹)
theorem p050_l05 : HasFDerivAt oscillation (0 : E 2 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds (0:E 2) hε] with h hh
  rw [mem_ball,dist_zero_right] at hh
  simp only [oscillation, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, ContinuousLinearMap.zero_apply, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖)]
  nlinarith [mul_le_of_le_one_right (sq_nonneg ‖h‖) (abs_sin_le_one ((‖h‖^2)⁻¹)),norm_nonneg h]
abbrev OscillatoryFlatness := p050_l05 -- 50:5-13 A quadratic envelope forces a zero total derivative despite the fast oscillation.

theorem exercise_8_4_1 : HasFDerivAt oscillation (0 : E 2 →L[ℝ] ℝ) 0 ∧ ¬ ContDiffAt ℝ 1 oscillation 0 := by
  refine ⟨p050_l05,?_⟩
  intro hc
  let F (t : ℝ) := t^2*sin ((t^2)⁻¹)
  have eq : F = oscillation ∘ fun t : ℝ => t • axis (0:Fin 2) := by
    ext t; simp [F,oscillation,norm_smul,axis]
  have zero : deriv F 0 = 0 := by
    rw [eq]; simpa [lineDeriv,Function.comp_def] using (p050_l05.hasLineDerivAt (axis 0)).lineDeriv
  have c : ContDiffAt ℝ 1 F 0 := by
    rw [eq]
    exact ContDiffAt.comp 0 (by simpa using hc) (by fun_prop)
  have cont : ContinuousAt (deriv F) 0 := by
    obtain ⟨V,b,v,h⟩ := _root_.mem_nhds_iff.mp (c.eventually (by simp))
    have cv : ContDiffOn ℝ 1 F V := fun x hx => (show ContDiffAt ℝ 1 F x from b hx).contDiffWithinAt
    exact (cv.continuousOn_deriv_of_isOpen v le_rfl).continuousAt (v.mem_nhds h)
  obtain ⟨δ,hδ,b⟩ := Metric.continuousAt_iff.mp cont 1 zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_gt ((1 + (δ^2)⁻¹)/(2*π))
  have j := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
  let t := √((n*(2*π))⁻¹)
  have hp : 0 < (n:ℝ)*(2*π) := by linarith [show 0 < (δ^2)⁻¹ by positivity]
  have ts : t^2 = ((n:ℝ)*(2*π))⁻¹ := sq_sqrt (by positivity)
  have ht : 0 < t := sqrt_pos.mpr (by positivity)
  have tδ : t < δ := by
    have l := (inv_lt_inv₀ hp (by positivity : 0 < (δ^2)⁻¹)).mpr (by linarith)
    rw [inv_inv] at l
    nlinarith
  have t1 : t < 1 := by
    have l := (inv_lt_one₀ hp).mpr (by linarith [show 0 < (δ^2)⁻¹ by positivity])
    nlinarith
  have r := (hasDerivAt_id' t).pow 2
  have e : deriv F t = -2/t := by
    have k := (r.mul (r.inv (pow_ne_zero 2 ht.ne')).sin).deriv
    change deriv F t = _ at k
    rw [k]
    have a : (t^2)⁻¹ = (n:ℝ)*(2*π) := by rw [ts,inv_inv]
    have q : sin (n*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 n
    have qa : sin ((t^2)⁻¹) = 0 := by rw [a,q]
    have ca : cos ((t^2)⁻¹) = 1 := by rw [a,cos_nat_mul_two_pi]
    simp only [Pi.pow_apply,Pi.inv_apply,qa,ca]
    norm_num; field_simp
  have m := b (x := t) (by simpa [Real.dist_eq,abs_of_pos ht] using tδ)
  rw [Real.dist_eq,zero,e,sub_zero,abs_lt] at m
  linarith [(lt_div_iff₀ ht).mp m.1]
abbrev FlatNotSmooth := exercise_8_4_1 -- 50:5-13 On the horizontal radius choose reciprocal squares at full periods to contradict continuity of the derivative.

def ratioX (z : E 2) := z 1*(z 1^2-z 0^2)/(z 0^2+z 1^2)^2
def ratioY (z : E 2) := z 0*(z 0^2-z 1^2)/(z 0^2+z 1^2)^2

theorem exercise_8_4_2 : (∀ z, HasPartial ratio (ratioX z) z 0 ∧ HasPartial ratio (ratioY z) z 1) ∧
    ¬ContinuousAt ratioX 0 ∧ ¬ContinuousAt ratioY 0 := by
  have jump (f : E 2 → ℝ) (v : E 2) (e : ∀ t : ℝ, f (t • v) = t⁻¹) : ¬ContinuousAt f 0 := by
    intro c
    have lim : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    have L := (c.tendsto.comp lim).mul (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
    have H : Tendsto (fun t : ℝ => f (t • v)*t) (𝓝[≠] 0) (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [e,inv_mul_cancel₀ ht]
    simpa using tendsto_nhds_unique L H
  refine ⟨?_,jump ratioX (plane 0 1) ?_,jump ratioY (plane 1 0) ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      simp [HasPartial,definition_8_3_8,HasLineDerivAt,ratio,ratioX,ratioY,axis,hasDerivAt_const]
    have x := (hasDerivAt_id' (0:ℝ)).const_add (z 0)
    have y := (hasDerivAt_id' (0:ℝ)).const_add (z 1)
    constructor
    · have q := (x.mul_const (z 1)).div ((x.pow 2).add_const (z 1^2)) (by simpa using radialNe hz)
      unfold HasPartial definition_8_3_8 HasLineDerivAt
      simp [ratio,axis]
      convert! q using 1
      simp [ratioX]; ring
    · have q := (y.const_mul (z 0)).div ((y.pow 2).const_add (z 0^2)) (by simpa using radialNe hz)
      unfold HasPartial definition_8_3_8 HasLineDerivAt
      simp [ratio,axis]
      convert! q using 1
      simp [ratioY]; ring
  all_goals
    intro t
    by_cases ht : t = 0
    · simp [ht,ratioX,ratioY]
    simp [ratioX,ratioY,plane]; field_simp
abbrev DiscontinuousPartials := exercise_8_4_2 -- 50:14-25 Both quotient formulas give zero at the origin but grow reciprocally on the transverse axes.

theorem exercise_8_4_3_a {f : E 2 → ℝ}
    (d : ∀ x ∈ ball (0:E 2) 1, DifferentiableAt ℝ f x)
    (b : ∀ x ∈ ball (0:E 2) 1, ∀ i, |part f x i| ≤ 1)
    (x) (hx : x ∈ ball (0:E 2) 1) : ‖fderiv ℝ f x‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro v hv
  rw [p040_l11 (d x hx).hasFDerivAt,Fin.sum_univ_two]
  have k (i : Fin 2) : ‖v i • part f x i‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b x hx i)).trans ((coordinateBound v i).trans_eq hv)
  exact (norm_add_le _ _).trans (by linarith [k 0,k 1])
abbrev UnitDiskOperatorBound := @exercise_8_4_3_a -- 50:26-56 The two coordinate bounds give the simple valid operator bound two.

theorem exercise_8_4_3_b {f : E 2 → ℝ}
    (d : ∀ x ∈ ball (0:E 2) 1, DifferentiableAt ℝ f x)
    (b : ∀ x ∈ ball (0:E 2) 1, ∀ i, |part f x i| ≤ 1) (e : |f 0| ≤ 1)
    (x) (hx : x ∈ ball (0:E 2) 1) : |f x| ≤ 3 := by
  have k := proposition_8_4_2 (convex_ball _ _) d (exercise_8_4_3_a d b) hx (mem_ball_self zero_lt_one)
  rw [sub_zero,Real.norm_eq_abs] at k
  rw [mem_ball,dist_zero_right] at hx
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
abbrev UnitDiskValueBound := @exercise_8_4_3_b -- 50:57-63 The radius and initial value give an absolute bound three.

theorem exercise_8_4_4 : (∀ t : ℝ, HasDerivAt (fun r => plane (sin r) (cos r))
    (plane (cos t) (-sin t)) t ∧ ‖plane (cos t) (-sin t)‖ = 1) ∧
    plane (sin 0) (cos 0) = plane (sin (2*π)) (cos (2*π)) := by
  refine ⟨fun t => ⟨hasPlaneDerivative (hasDerivAt_sin _) (hasDerivAt_cos _),?_⟩,by simp⟩
  rw [p020_l27,Fin.sum_univ_two]
  simp [plane,cos_sq_add_sin_sq]
abbrev CircleNoRolle := exercise_8_4_4 -- 50:64-71 The closed circle path has a unit tangent everywhere including the extended endpoints.

def RayBound (f : E 2 → ℝ) (M : ℝ) := ∀ v : E 2, ‖v‖ = 1 → ∀ t : ℝ,
  ∃ a, HasDerivAt (fun r : ℝ => f (r • v)) a t ∧ |a| ≤ M
theorem exercise_8_4_6_a {f : E 2 → ℝ} {M : ℝ} (h : RayBound f M) : ContinuousAt f 0 := by
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨ε/(|M|+1),by positivity,fun x hx => ?_⟩
  rw [dist_zero_right,lt_div_iff₀ (by positivity)] at hx
  by_cases e : x = 0
  · simpa [e] using he
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have d := h v hv
  have b := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun r : ℝ => f (r • v)) (𝕜 := ℝ) (fun t _ => (d t).choose_spec.1.differentiableAt)
    (fun t _ => by rw [(d t).choose_spec.1.deriv]; exact (d t).choose_spec.2)
    (mem_univ 0) (mem_univ ‖x‖)
  simp [v,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr e)] at b
  rw [Real.dist_eq]
  exact b.trans_lt (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg x),norm_nonneg x])
abbrev RadialContinuity := @exercise_8_4_6_a -- 50:90-98 Normalize a nonzero point and apply the one-dimensional estimate along its diameter.

open scoped Classical in
def rays (z : E 2) := if z 0 = 0 then z 1 else if Irrational (z 1/z 0) then z 0 else 0

theorem exercise_8_4_6_b : RayBound rays 1 ∧ ∀ z ≠ 0, ¬ContinuousAt rays z := by
  constructor
  · intro v hv t
    have hom (r : ℝ) : rays (r • v) = r*rays v := by
      by_cases hr : r = 0
      · simp [hr,rays]
      by_cases h : v 0 = 0
      · simp [rays,h]
      simp only [rays, PiLp.smul_apply,smul_eq_mul]
      by_cases vq : Irrational (v 1/v 0)
      · have vr : Irrational (r * v 1 / (r * v 0)) := by rwa [mul_div_mul_left _ _ hr]
        simp [h,hr,vq,vr]
      · have vr : ¬Irrational (r * v 1 / (r * v 0)) := by rwa [mul_div_mul_left _ _ hr]
        simp [h,hr,vq,vr]
    refine ⟨rays v,?_,?_⟩
    · simp_rw [hom]; simpa using (hasDerivAt_id' t).mul_const (rays v)
    · unfold rays; split_ifs <;> first | exact (coordinateBound _ _).trans_eq hv | simp
  intro z hz hc
  by_cases hx : z 0 = 0
  · have hy : z 1 ≠ 0 := fun h => hz (by ext i; fin_cases i; exact hx; exact h)
    have t : Tendsto (fun r : ℝ => plane r (z 1)) (𝓝[≠] 0) (𝓝 z) := by
      have e : plane 0 (z 1) = z := by ext i; fin_cases i <;> simp [plane,hx]
      have c : Continuous (fun r : ℝ => plane r (z 1)) := continuousPlane continuous_id continuous_const
      simpa only [e] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have lim : Tendsto (fun r : ℝ => |rays (plane r (z 1))|) (𝓝[≠] 0) (𝓝 0) := by
      have u : Tendsto (fun r : ℝ => |r|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u (Eventually.of_forall fun r => abs_nonneg _)
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [rays,plane,show r ≠ 0 from hr]; split <;> simp
    have e := tendsto_nhds_unique (hc.tendsto.comp t).abs lim
    simp [rays,hx,hy] at e
  let g (r : ℝ) := plane (z 0) (z 0*r)
  let s := z 1/z 0
  have eq : g s = z := by ext i; fin_cases i <;> simp [g,plane,s,hx] <;> field_simp
  have c : ContinuousAt (rays ∘ g) s := ContinuousAt.comp (by rwa [eq]) (show Continuous g from
    continuousPlane continuous_const (by fun_prop)).continuousAt
  obtain ⟨δ,hδ,b⟩ := Metric.continuousAt_iff.mp c (|z 0|/3) (by positivity)
  classical
  have k (r : ℝ) (hr : s < r) (hr' : r < s+δ) :
      |(if Irrational r then z 0 else 0)-rays z| < |z 0|/3 := by
    have j := b (x := r) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]; linarith)
    simp [Function.comp_apply,eq,g,plane,rays,hx,Real.dist_eq,mul_div_cancel_left₀] at j
    simpa [rays,hx] using j
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show s < s+δ by linarith)
  obtain ⟨a,ha,ha₁,ha₂⟩ := exists_irrational_btwn (show s < s+δ by linarith)
  have kr := k r hr hr'
  have ka := k a ha₁ ha₂
  rw [if_neg r.not_irrational] at kr
  rw [if_pos ha] at ka
  have q := abs_sub_le (z 0) (rays z) 0
  rw [abs_sub_comm 0] at kr
  rw [sub_zero] at q
  linarith [abs_pos.mpr hx]
abbrev DiscontinuousRays := exercise_8_4_6_b -- 50:99-100 A homogeneous function selects a slope by rationality; on the vertical axis it returns height.

end Lebl.BasicAnalysis2.Chapter08
