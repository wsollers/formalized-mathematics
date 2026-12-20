import Lebl.BasicAnalysis2.Chapter08.Charts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Function Real Metric
open scoped Topology Matrix ContDiff

theorem exercise_8_5_6 {a b : ℝ} (hab : a < b) (γ : ℝ → E 2)
    (c : ContDiffOn ℝ 1 γ (Ioo a b)) (nz : ∀ t ∈ Ioo a b, deriv γ t 0 ≠ 0) :
    ∃ (J : Set ℝ) (g : ℝ → ℝ), IsOpen J ∧ OrdConnected J ∧ J.Nonempty ∧
      ContDiffOn ℝ 1 g J ∧ ∀ x y, plane x y ∈ γ '' Ioo a b ↔ x ∈ J ∧ y = g x := by
  let I := Ioo a b
  let u := fun t => γ t 0
  let v := fun t => γ t 1
  have cu : ContDiffOn ℝ 1 u I := (contDiffOn_piLp 2).mp c 0
  have cv : ContDiffOn ℝ 1 v I := (contDiffOn_piLp 2).mp c 1
  have d (t) (ht : t ∈ I) : HasStrictDerivAt u (deriv γ t 0) t :=
    (cu.contDiffAt (isOpen_Ioo.mem_nhds ht)).hasStrictDerivAt'
      ((coord 0).hasFDerivAt.comp_hasDerivAt t
        ((c.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt) one_ne_zero
  have inj : InjOn u I := by
    have aux (x y) (hx : x ∈ I) (hy : y ∈ I) (lt : x < y) (e : u x = u y) : False := by
      have s : Icc x y ⊆ I := fun _ hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
      obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope u (fun r => deriv γ r 0) lt
        (cu.continuousOn.mono s) (fun r hr => (d r (s (Ioo_subset_Icc_self hr))).hasDerivAt)
      exact nz t (s (Ioo_subset_Icc_self ht)) (by simpa [e] using eq)
    intro x hx y hy e
    exact le_antisymm (le_of_not_gt fun lt => aux _ _ hy hx lt e.symm)
      (le_of_not_gt fun lt => aux _ _ hx hy lt e)
  let J := u '' I
  have oj : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t,ht,rfl⟩
    rw [← (d t ht).map_nhds_eq (nz t ht),mem_map]
    exact mem_of_superset (isOpen_Ioo.mem_nhds ht) (subset_preimage_image u I)
  let h := invFunOn u I
  have left : LeftInvOn h u I := inj.leftInvOn_invFunOn
  have hm : MapsTo h J I := by rintro _ ⟨t,ht,rfl⟩; rwa [left ht]
  have dh (t) (ht : t ∈ I) : HasDerivAt h (deriv u t)⁻¹ (u t) := by
    rw [(d t ht).hasDerivAt.deriv]
    exact ((d t ht).to_local_left_inverse (nz t ht)
      ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun _ hs => left hs)).hasDerivAt
  have ch : ContDiffOn ℝ 1 h J := by
    have hd : DifferentiableOn ℝ h J := by
      rintro _ ⟨t,ht,rfl⟩
      exact (dh t ht).differentiableAt.differentiableWithinAt
    have dc : ContinuousOn (deriv u) I := cu.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    have q : ContinuousOn (fun y => (deriv u (h y))⁻¹) J := by
      apply (dc.comp hd.continuousOn hm).inv₀
      intro y hy
      rw [Function.comp_apply,(d _ (hm hy)).hasDerivAt.deriv]; exact nz _ (hm hy)
    rw [show (1:ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen oj,contDiffOn_zero]
    refine ⟨hd,by simp,q.congr ?_⟩
    rintro _ ⟨t,ht,rfl⟩; dsimp only; rw [(dh t ht).deriv,left ht]
  refine ⟨J,v ∘ h,oj,isPreconnected_iff_ordConnected.mp (isPreconnected_Ioo.image u cu.continuousOn),
    (nonempty_Ioo.mpr hab).image u,cv.comp ch hm,?_⟩
  intro x y
  constructor
  · rintro ⟨t,ht,e⟩
    have a : u t = x := congrArg (fun z : E 2 => z 0) e
    have b : v t = y := congrArg (fun z : E 2 => z 1) e
    exact ⟨⟨t,ht,a⟩,by rw [Function.comp_apply,← a,left ht,b]⟩
  · rintro ⟨⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,by rw [Function.comp_apply,left ht]; exact (planeEta _).symm⟩
abbrev RegularFirstCoordinate := @exercise_8_5_6 -- 58:41-46 The first coordinate is injective by Rolle and its open interval image supports a smooth graph.

def ripple (t : ℝ) := t^2*sin (t⁻¹)+t/2
def ripplePair (z : E 2) := plane (ripple (z 0)) (z 1)
theorem rippleAtZero : HasDerivAt ripple (1/2) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds (0:ℝ) hε] with h hh
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hh
  rw [show ripple (0+h)-ripple 0-h • (1/2:ℝ) = h^2*sin (h⁻¹) by simp [ripple]; ring]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg h)]
  nlinarith [sq_abs h,abs_nonneg h,mul_le_of_le_one_right (sq_nonneg h) (abs_sin_le_one (h⁻¹))]
theorem rippleDeriv : Differentiable ℝ ripple := by
  intro x
  by_cases hx : x = 0
  · subst x; exact rippleAtZero.differentiableAt
  unfold ripple; fun_prop (disch := assumption)
theorem exercise_8_5_7_a : Differentiable ℝ ripplePair := by
  intro z
  exact (exercise_8_3_4 rippleDeriv differentiable_id z).differentiableAt
abbrev DifferentiableRipple := exercise_8_5_7_a -- 58:47-53 Direct quadratic error at zero and ordinary calculus elsewhere.
theorem exercise_8_5_7_b : (fderiv ℝ ripplePair 0).IsInvertible := by
  have e : HasFDerivAt ripplePair (op !![1/2,0;0,1]) 0 := by
    simpa [rippleAtZero.deriv] using! exercise_8_3_4 rippleDeriv (differentiable_id (𝕜 := ℝ) (E := ℝ)) 0
  rw [e.fderiv]
  apply opRegular; norm_num [Matrix.det_fin_two]
abbrev RippleRegularOrigin := exercise_8_5_7_b -- 58:54-54 The central differential has diagonal entries one half and one.

theorem exercise_8_5_7_c (U : Set (E 2)) (hu : U ∈ 𝓝 0) : ¬ InjOn ripplePair U := by
  intro inj
  have c : Continuous (fun t : ℝ => plane t 0) := continuousPlane continuous_id continuous_const
  have z : plane 0 0 = 0 := by ext i; fin_cases i <;> simp [plane]
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ((c.tendsto 0) (by rwa [z] : U ∈ 𝓝 (plane 0 0)))
  let I := Ioo (-δ) δ
  have oi : IsOpen I := isOpen_Ioo
  have s (t) (ht : t ∈ I) : plane t 0 ∈ U := h (by simpa [I,mem_Ioo,mem_ball,Real.dist_eq,abs_lt] using ht)
  have k : InjOn ripple I := by
    intro x hx y hy e
    have b := inj (s x hx) (s y hy) (by simp [ripplePair,plane,e])
    exact congrArg (fun w : E 2 => w 0) b
  rcases rippleDeriv.continuous.continuousOn.strictMonoOn_of_injOn_Ioo
      (by linarith : -δ < δ) k with m|m
  · obtain ⟨n,hn⟩ := exists_nat_gt (δ⁻¹/(2*π))
    have q := (div_lt_iff₀ two_pi_pos).mp hn
    let t : ℝ := ((n:ℝ)*(2*π))⁻¹
    have hp := (inv_pos.mpr hδ).trans q
    have ht : 0 < t := inv_pos.mpr hp
    have ti : t ∈ I := ⟨by linarith,by simpa [t] using (inv_lt_inv₀ hp (inv_pos.mpr hδ)).mpr q⟩
    have b : 0 ≤ derivWithin ripple I t := m.monotoneOn.derivWithin_nonneg
    rw [derivWithin_of_isOpen oi ti] at b
    have a := hasDerivAt_id' t
    have d := (((a.pow 2).mul (a.inv ht.ne').sin).add (a.div_const 2)).deriv
    change deriv ripple t = _ at d
    have e : sin (n*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 n
    rw [d] at b
    have u : sin t⁻¹ = 0 := by simpa [t] using e
    have v : cos t⁻¹ = 1 := by simp [t,cos_nat_mul_two_pi]
    simp only [Pi.pow_apply,Pi.inv_apply,u,v,mul_zero,zero_add,one_mul] at b
    field_simp at b
    <;> nlinarith
  · have b : derivWithin ripple I 0 ≤ 0 := m.antitoneOn.derivWithin_nonpos
    rw [derivWithin_of_isOpen oi (show 0 ∈ I from ⟨by linarith,hδ⟩),rippleAtZero.deriv] at b
    norm_num at b
abbrev RippleFolds := exercise_8_5_7_c -- 58:55-56 Local injectivity would force monotonicity, contradicted by opposite derivative signs arbitrarily close to zero.

theorem exercise_8_5_7_d : ¬ ContDiffAt ℝ 1 ripplePair 0 := by
  intro h
  obtain ⟨A,ha⟩ := exercise_8_5_7_b
  have d : HasFDerivAt ripplePair A.toContinuousLinearMap 0 := by rw [ha]; exact (exercise_8_5_7_a 0).hasFDerivAt
  let e := h.toOpenPartialHomeomorph ripplePair d one_ne_zero
  exact exercise_8_5_7_c e.source (e.open_source.mem_nhds (h.mem_toOpenPartialHomeomorph_source d one_ne_zero)) e.injOn
abbrev RippleNotSmooth := exercise_8_5_7_d -- 58:57-58 Inverse chart existence rules out continuous differentiability at zero.

theorem p042_l69_counterexample : Differentiable ℝ ripplePair ∧ Jacobian ripplePair 0 ≠ 0 ∧
    ¬∃ U ∈ 𝓝 (0:E 2), InjOn ripplePair U := by
  refine ⟨exercise_8_5_7_a,(p051_l11 _).mp exercise_8_5_7_b,?_⟩
  rintro ⟨U,h,k⟩; exact exercise_8_5_7_c U h k
abbrev NonsingularButNotLocal := p042_l69_counterexample -- 42:68-70 A nonvanishing determinant at one point does not alone force local invertibility.
theorem p042_l69_corrected {n : ℕ} {f : E n → E n} {x : E n}
    (h : ContDiffAt ℝ 1 f x) (k : Jacobian f x ≠ 0) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨A,e⟩ := (p051_l11 (fderiv ℝ f x)).mpr k
  have d : HasFDerivAt f A.toContinuousLinearMap x := by
    rw [e]; exact (h.differentiableAt one_ne_zero).hasFDerivAt
  let u := h.toOpenPartialHomeomorph f d one_ne_zero
  exact ⟨u.source,u.open_source.mem_nhds (h.mem_toOpenPartialHomeomorph_source d one_ne_zero),u.injOn⟩
abbrev SmoothNonsingularLocal := @p042_l69_corrected -- 42:68-70 With the later continuous differentiability hypothesis the inverse chart supplies the asserted neighborhood.

end Lebl.BasicAnalysis2.Chapter08
