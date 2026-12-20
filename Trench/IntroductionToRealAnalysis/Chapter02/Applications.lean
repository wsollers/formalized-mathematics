import Trench.IntroductionToRealAnalysis.Chapter02.Logarithms

/-! §2.3. Endpoint secants, a conserved determinant and tangent intercepts. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Real Filter Set Topology
variable {f g F G p : ℝ → ℝ} {a b c d e t : ℝ}

theorem betweenTraces {u : ℝ → ℝ} (h : a < b) (m : ContinuousOn u (Ioo a b))
    (l : Tendsto u (𝓝[>] a) (𝓝 d)) (r : Tendsto u (𝓝[<] b) (𝓝 e))
    (w : t ∈ uIoo d e) : ∃ x ∈ Ioo a b, u x = t := by
  have L : 𝓝[>] a ≤ 𝓟 (Ioo a b) := le_principal_iff.mpr (Ioo_mem_nhdsGT h)
  have R : 𝓝[<] b ≤ 𝓟 (Ioo a b) := le_principal_iff.mpr (Ioo_mem_nhdsLT h)
  rw [uIoo_eq_union] at w
  exact w.elim (fun h => isPreconnected_Ioo.intermediate_value_Ioo L R m l r h)
    (fun h => isPreconnected_Ioo.intermediate_value_Ioo R L m r l h)

-- @95:43-47 IntermediateRightSecant
theorem exercise_2_3_17 (h : a < b) (m : ContinuousOn f (Icc a b))
    (u : HasDerivWithinAt f d (Ici a) a) (w : t ∈ uIoo d ((f b-f a)/(b-a))) :
    ∃ x ∈ Ioo a b, f x-f a = t*(x-a) := by
  have v : ContinuousOn (slope f a) (Ioc a b) := by
    rw [show slope f a = fun x => (f x-f a)/(x-a) from funext fun _ => slope_def_field ..]
    exact ((m.mono Ioc_subset_Icc_self).sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) fun _ hx => sub_ne_zero.mpr hx.1.ne'
  have e := (v b ⟨h,le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsLT h) : 𝓝[<] b ≤ 𝓝[Ioc a b] b)
  rw [slope_def_field] at e
  obtain ⟨x,hx,k⟩ := betweenTraces h (v.mono Ioo_subset_Ioc_self) (p088_l11.1.mp u) e w
  rw [slope_def_field] at k
  exact ⟨x,hx,(div_eq_iff (sub_ne_zero.mpr hx.1.ne')).mp k⟩

-- @95:48-54 OneEndpointHasPrescribedSecant
theorem exercise_2_3_18 (h : a < b) (m : ContinuousOn f (Icc a b))
    (u : HasDerivWithinAt f d (Ici a) a) (v : HasDerivWithinAt f e (Iic b) b)
    (l : d < t) (r : t < e) (w : (f b-f a)/(b-a) ≠ t) :
    ∃ x ∈ Ioo a b, f x-f a = t*(x-a) ∨ f x-f b = t*(x-b) := by
  rcases w.lt_or_gt with z|z
  · have q : ContinuousOn (slope f b) (Ico a b) := by
      rw [show slope f b = fun x => (f x-f b)/(x-b) from funext fun _ => slope_def_field ..]
      exact ((m.mono Ico_subset_Icc_self).sub continuousOn_const).div
        (continuousOn_id.sub continuousOn_const) fun _ hx => sub_ne_zero.mpr hx.2.ne
    have k := (q a ⟨le_rfl,h⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT h) Ioo_subset_Ico_self) :
        𝓝[>] a ≤ 𝓝[Ico a b] a)
    rw [slope_comm,slope_def_field] at k
    obtain ⟨x,hx,mx⟩ := betweenTraces h (q.mono Ioo_subset_Ico_self) k (p088_l11.2.mp v)
      (mem_uIoo_of_lt z r)
    rw [slope_def_field] at mx
    exact ⟨x,hx,Or.inr ((div_eq_iff (sub_ne_zero.mpr hx.2.ne)).mp mx)⟩
  · obtain ⟨x,hx,t⟩ := exercise_2_3_17 h m u (mem_uIoo_of_lt l z)
    exact ⟨x,hx,Or.inl t⟩

-- @96:9-10 FillCircularQuotientAtEveryMultiple
theorem exercise_2_3_20_a (n : ℕ) (p : 0 < n) (k : ℤ) :
    let a := k * π
    let c := cos (n*a)/cos a
    ContinuousAt (fun x => if x = a then c else sin (n*x)/(n*sin x)) a := by
  intro a c
  have q : (n:ℝ) ≠ 0 := by positivity
  have z : sin a = 0 := sin_int_mul_pi k
  have t : sin (n*a) = 0 := by
    simpa [a,mul_assoc] using sin_int_mul_pi (n*k)
  have m : cos a ≠ 0 := by
    intro e; have h := sin_sq_add_cos_sq a; rw [z,e] at h; norm_num at h
  have u := ((hasDerivAt_id' a).const_mul (n:ℝ)).sin
  have v := (hasDerivAt_sin a).const_mul (n:ℝ)
  have l := (exercise_2_3_8_a le_rfl (hasDerivAt_iff_tendsto_slope.mp u)
    (hasDerivAt_iff_tendsto_slope.mp v) t (by simp [z]) (mul_ne_zero q m)).1
  have e : cos (n*a)*(n*1)/(n*cos a) = c := by unfold c; field_simp
  rw [e] at l
  rw [continuousAt_iff_punctured_nhds,if_pos rfl]
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a) using (if_neg hx).symm

def solves (f F p : ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Ioo a b, HasDerivAt f (F x) x ∧ HasDerivAt F (-(p x*f x)) x

-- @96:45-52 ConservedWronskian
theorem exercise_2_3_25_a (u : solves f F p a b) (v : solves g G p a b)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    F x*g x-f x*G x = F y*g y-f y*G y := by
  apply theorem_2_3_12 (f := fun x => F x*g x-f x*G x) ordConnected_Ioo _ hx hy
  intro z hz
  obtain ⟨df,du⟩ := u z hz
  obtain ⟨dg,dv⟩ := v z hz
  exact (((du.fun_mul dg).fun_sub (df.fun_mul dv)).congr_deriv (by ring)).hasDerivWithinAt

-- @96:53-55 WronskianZeroSeparation
theorem exercise_2_3_25_b (u : solves f F p a b) (v : solves g G p a b)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (lt : x < y)
    (w : F x*g x-f x*G x ≠ 0) (zx : f x = 0) (zy : f y = 0) :
    ∃ z ∈ Ioo x y, g z = 0 := by
  by_contra! neg
  have sub : Icc x y ⊆ Ioo a b := ordConnected_Ioo.out hx hy
  have nz (z) (hz : z ∈ Icc x y) : g z ≠ 0 := by
    rcases hz.1.eq_or_lt with e|e
    · subst z; intro t; simp [t,zx] at w
    rcases hz.2.eq_or_lt with r|r
    · subst z; intro t; rw [exercise_2_3_25_a u v hx hy] at w; simp [t,zy] at w
    exact neg z ⟨e,r⟩
  have d (z) (hz : z ∈ Icc x y) := (u z (sub hz)).1.div (v z (sub hz)).1 (nz z hz)
  obtain ⟨z,hz,t⟩ := theorem_2_3_8 (f := f / g)
    (F := fun z => (F z*g z-f z*G z)/g z^2) lt
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (fun z hz => d z (Ioo_subset_Icc_self hz)) (by simp [zx,zy])
  apply w
  rw [exercise_2_3_25_a u v hx (sub (Ioo_subset_Icc_self hz))]
  exact (div_eq_zero_iff.mp t).resolve_right (pow_ne_zero _ (neg z hz))

theorem absPole : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (approach 0).abs,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0) using abs_pos.mpr hx

-- @97:3-16 VerticalTangentAtSignedRoot
theorem exercise_2_3_26 :
    Tendsto (slope (fun x : ℝ => if 0 ≤ x then √x else -√(-x)) 0) (𝓝[≠] 0) atTop := by
  have t : Tendsto (fun x => √|x|) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (approach 0).abs.sqrt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0) using sqrt_pos.mpr (abs_pos.mpr hx)
  refine (tendsto_inv_nhdsGT_zero.comp t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rcases hx.lt_or_gt with h|h
  · simp [Function.comp_def,slope_def_field,abs_of_neg h,h.not_ge]
    field_simp [sqrt_pos.mpr (neg_pos.mpr h)]
    have p := sqrt_pos.mpr (neg_pos.mpr h)
    field_simp
    nlinarith [sq_sqrt (neg_pos.mpr h).le]
  · simp [Function.comp_def,slope_def_field,abs_of_pos h,h.le]
    field_simp [sqrt_pos.mpr h]
    nlinarith [sq_sqrt h.le]

-- @97:17-19 InfiniteSlopeWithoutContinuity
theorem exercise_2_3_27 :
    Tendsto (slope (fun x : ℝ => x/|x|) 0) (𝓝[≠] 0) atTop ∧
    ¬ ContinuousAt (fun x : ℝ => x/|x|) 0 := by
  refine ⟨(tendsto_inv_nhdsGT_zero.comp absPole).congr' ?_,fun u => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
    simp [Function.comp_def,slope_def_field]; field_simp
  · have t := tendsto_nhds_unique example_2_1_8.2 (exercise_2_2_2.mp u).2
    norm_num at t

def intercept (f : ℝ → ℝ) (x t : ℝ) := ∃ d, HasDerivAt f d x ∧ d ≠ 0 ∧ f x + d*(t-x) = 0

-- @97:22-26 ProductSharesTangentIntercept
theorem exercise_2_3_28_a (u : HasDerivAt f 0 a) (v : HasDerivAt g d a) (p : f a*d ≠ 0) :
    intercept (fun x => f x*g x) a (a-g a/d) ∧ intercept g a (a-g a/d) := by
  have n : d ≠ 0 := right_ne_zero_of_mul p
  exact ⟨⟨f a*d,(u.fun_mul v).congr_deriv (by ring),p,by field_simp; ring⟩,
    ⟨d,v,n,by field_simp; ring⟩⟩

-- @97:27-30 ProductByLinearFactor
theorem exercise_2_3_28_b (u : HasDerivAt f 0 a) (p : f a ≠ 0) (b : ℝ) :
    intercept (fun x => f x*(x-b)) a b :=
  ⟨_,(u.fun_mul ((hasDerivAt_id' a).sub_const b)).congr_deriv
    (show _ = f a by ring),p,by ring⟩

-- @97:31-34 ProductByDoubleFactor
theorem exercise_2_3_28_c (u : HasDerivAt f 0 a) (p : f a ≠ 0) (e : a ≠ b) :
    intercept (fun x => f x*(x-b)^2) a ((a+b)/2) := by
  refine ⟨2*f a*(a-b),(u.fun_mul (((hasDerivAt_id' a).sub_const b).pow 2)).congr_deriv
    (by norm_num; ring),mul_ne_zero (mul_ne_zero (by norm_num) p) (sub_ne_zero.mpr e),by ring⟩

-- @97:35-39 QuadraticVertexIntercept
theorem exercise_2_3_28_d (h : a ≠ 0) (k : b^2-4*a*c ≠ 0) (t : ℝ) :
    intercept (fun x => (a*x^2+b*x+c)*(x-t)) (-b/(2*a)) t := by
  apply exercise_2_3_28_b
  · exact ((((hasDerivAt_pow 2 _).const_mul a).fun_add
      ((hasDerivAt_id' _).const_mul b)).add_const c).congr_deriv (by norm_num; field_simp; ring)
  · intro v; apply k; field_simp at v; nlinarith

-- @97:40-48 ThirdRootFromMidpoint
theorem exercise_2_3_28_e (h : a ≠ b) (p : d ≠ 0) (c : ℝ) :
    intercept (fun x => d*(x-a)*(x-b)*(x-c)) ((a+b)/2) c := by
  apply exercise_2_3_28_b
  · exact ((((hasDerivAt_id' _).sub_const a).const_mul d).fun_mul
      ((hasDerivAt_id' _).sub_const b)).congr_deriv (by ring)
  · exact mul_ne_zero (mul_ne_zero p (by intro e; apply h; linarith))
      (by intro e; apply h; linarith)

abbrev IntermediateRightSecant := @exercise_2_3_17
abbrev OneEndpointHasPrescribedSecant := @exercise_2_3_18
abbrev FillCircularQuotientAtEveryMultiple := @exercise_2_3_20_a
abbrev ConservedWronskian := @exercise_2_3_25_a
abbrev WronskianZeroSeparation := @exercise_2_3_25_b
abbrev VerticalTangentAtSignedRoot := @exercise_2_3_26
abbrev InfiniteSlopeWithoutContinuity := @exercise_2_3_27
abbrev ProductSharesTangentIntercept := @exercise_2_3_28_a
abbrev ProductByLinearFactor := @exercise_2_3_28_b
abbrev ProductByDoubleFactor := @exercise_2_3_28_c
abbrev QuadraticVertexIntercept := @exercise_2_3_28_d
abbrev ThirdRootFromMidpoint := @exercise_2_3_28_e

end
end Trench.IntroductionToRealAnalysis.Chapter02
