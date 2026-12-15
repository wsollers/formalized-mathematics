import Zorich.MathematicalAnalysis1.Chapter08.Applications
import Zorich.MathematicalAnalysis1.Chapter08.Systems

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Filter Topology Metric Set Real Chapter07 Chapter08
open scoped RealInnerProductSpace

-- 570:48-56 A displacement annihilates the ellipsoid differential precisely on the stated plane.
theorem midterm_4_5_a (a b c x y z u v w : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : x^2/a^2+y^2/b^2+z^2/c^2 = 1) :
    (HasDerivAt (fun t : ℝ => (x+t*(u-x))^2/a^2+(y+t*(v-y))^2/b^2+(z+t*(w-z))^2/c^2)
      0 0 ↔ x*u/a^2+y*v/b^2+z*w/c^2 = 1) ∧
    (x/a^2 ≠ 0 ∨ y/b^2 ≠ 0 ∨ z/c^2 ≠ 0) := by
  have d := p509_l04 a b c x y z u v w 1 h
  refine ⟨⟨fun k => by linarith [d.unique k],fun k => by simpa [k] using d⟩,?_⟩
  by_contra! e
  simp [div_eq_zero_iff,ha.ne',hb.ne',hc.ne'] at e
  simp [e.1,e.2.1,e.2.2] at h
abbrev EllipsoidPlaneKernel := @midterm_4_5_a

def axes (a x : Point 3) : Point 3 := WithLp.toLp 2 (fun i => a i*x i)

private lemma contAxes (a : Point 3) : Continuous (axes a) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => continuous_const.mul (PiLp.continuous_apply _ _ i))

def nearest (a : Point 3) (t : ℝ) (u : Point 3) :=
  ‖u‖ = 1 ∧ ∀ v : Point 3, ‖v‖ = 1 →
    ‖axes a u - (t/√3) • a‖ ≤ ‖axes a v - (t/√3) • a‖

-- 570:57-68 In normalized coordinates the ellipsoid is the unit sphere; a closest point exists for each t.
theorem midterm_4_5_b_exists (a : Point 3) (p : ∀ i, 0 < a i) :
    (∀ x : Point 3, (∑ i, (x i)^2/(a i)^2) = 1 ↔ ∃ u, ‖u‖ = 1 ∧ axes a u = x) ∧
    (∑ i, (((1:ℝ)/√3)*a i)^2/(a i)^2) = 1 ∧ ∀ t, ∃ u, nearest a t u := by
  have n (x : Point 3) : (∑ i, (x i)^2/(a i)^2) = 1 ↔ ∃ u, ‖u‖ = 1 ∧ axes a u = x := by
    constructor
    · intro k
      refine ⟨WithLp.toLp 2 (fun i => x i / a i),?_,?_⟩
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq]
        simpa [div_pow] using k
      ext i; exact mul_div_cancel₀ _ (p i).ne'
    rintro ⟨u,hu,rfl⟩
    rw [← show ‖u‖^2 = 1 by rw [hu,one_pow],EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (a i*u i)^2/(a i)^2 = _
    have := p i; field_simp
  have k : (∑ i, (((1:ℝ)/√3)*a i)^2/(a i)^2) = 1 := by
    have w (i) : (((1:ℝ)/√3)*a i)^2/(a i)^2 = 1/3 := by
      rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      have := p i; field_simp
    simp_rw [w]; norm_num
  refine ⟨n,k,fun t => ?_⟩
  obtain ⟨v,hv,_⟩ := (n ((1/√3:ℝ) • a)).mp k
  have c : Continuous (fun z => ‖axes a z - (t/√3) • a‖) :=
    ((contAxes a).sub continuous_const).norm
  obtain ⟨u,hu,m⟩ := (isCompact_sphere (0 : Point 3) 1).exists_isMinOn
    ⟨v,by simpa [mem_sphere] using hv⟩ c.continuousOn
  exact ⟨u,by simpa [mem_sphere] using hu,fun z hz => m (by simpa [mem_sphere] using hz)⟩
abbrev NearestEllipsoidExistence := @midterm_4_5_b_exists

-- 570:57-68 Every choice of closest points tends to (a³,b³,c³)/√(a⁴+b⁴+c⁴).
theorem midterm_4_5_b (a : Point 3) (p : ∀ i, 0 < a i)
    (u : ℝ → Point 3) (q : ∀ t, nearest a t (u t)) :
    Tendsto (fun t => axes a (u t)) atTop
      (𝓝 (WithLp.toLp 2 (fun i => (a i)^3/√(∑ j, (a j)^4)) : Point 3)) := by
  let w := axes a a
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (fun h =>
    (mul_pos (p 0) (p 0)).ne' (congrArg (fun z : Point 3 => z 0) h))
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,abs_of_pos hw,hw.ne']
  have inner (z : Point 3) : ⟪axes a z,a⟫ = ‖w‖*⟪z,v⟫ := by
    rw [← real_inner_smul_right,show ‖w‖ • v = w by simp [v,smul_smul,hw.ne']]
    simp [w,axes,PiLp.inner_apply,mul_assoc,mul_comm,mul_left_comm]
  have bound (t : ℝ) (ht : 0 < t) :
      ‖u t-v‖^2 ≤ (√3*‖axes a v‖^2/‖w‖)/t := by
    have m := pow_le_pow_left₀ (norm_nonneg _) ((q t).2 v hv) 2
    rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_right,
      inner,inner,real_inner_self_eq_norm_sq,hv] at m
    rw [norm_sub_sq_real,(q t).1,hv,le_div_iff₀ ht,le_div_iff₀ hw]
    have s : 0 < √3 := by positivity
    field_simp at m
    nlinarith [mul_nonneg s.le (sq_nonneg ‖axes a (u t)‖)]
  have l : Tendsto u atTop (𝓝 v) := by
    have b := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0:ℝ)))
      ((tendsto_const_nhds (x := √3*‖axes a v‖^2/‖w‖)).div_atTop tendsto_id)
      (Eventually.of_forall fun t => sq_nonneg ‖u t-v‖)
      ((eventually_gt_atTop 0).mono bound)
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [dist_eq_norm,sqrt_sq,abs_of_nonneg] using b.sqrt
  have e : ‖w‖ = √(∑ j, (a j)^4) := by
    rw [← sqrt_sq (norm_nonneg w),EuclideanSpace.real_norm_sq_eq]
    congr 1; apply Finset.sum_congr rfl
    intro i _; change (a i*a i)^2 = _; ring
  convert! ((contAxes a).tendsto v).comp l using 2 <;> try rfl
  ext i; change (a i)^3/_ = a i*(‖w‖⁻¹*(a i*a i))
  rw [e]; ring
abbrev DistantEllipsoidLimit := @midterm_4_5_b

def unitRing := {z : ℝ × ℝ | z.1^2+z.2^2 = 1}

-- 571:3-7 The zero level is the axes; the other levels are rectangular hyperbolas.
theorem midterm_4_6_a_levels (x y k : ℝ) :
    (x*y = 0 ↔ x = 0 ∨ y = 0) ∧ (k ≠ 0 → (x*y = k ↔ x ≠ 0 ∧ y = k/x)) := by
  refine ⟨mul_eq_zero,fun h => ⟨fun e => ?_,?_⟩⟩
  · have p : x ≠ 0 := by rintro rfl; simp [← e] at h
    exact ⟨p,(eq_div_iff p).mpr (by rw [mul_comm,e])⟩
  rintro ⟨p,rfl⟩; field_simp
abbrev RectangularHyperbolaLevels := @midterm_4_6_a_levels

-- 571:3-7 The two diagonal pairs give all extrema: ±1/2, with each coordinate of magnitude 1/√2.
theorem midterm_4_6_a (x y : ℝ) (h : x^2+y^2 = 1) :
    -1/2 ≤ x*y ∧ x*y ≤ 1/2 ∧ (x*y = 1/2 ↔ x = y) ∧ (x*y = -1/2 ↔ x = -y) ∧
    (IsLocalExtrOn (fun z : ℝ × ℝ => z.1*z.2) unitRing (x,y) ↔ x^2 = y^2) := by
  have l : -1/2 ≤ x*y := by nlinarith [sq_nonneg (x+y)]
  have u : x*y ≤ 1/2 := by nlinarith [sq_nonneg (x-y)]
  refine ⟨l,u,⟨fun e => by nlinarith [sq_nonneg (x-y)],fun e => by rw [e] at h ⊢; nlinarith⟩,
    ⟨fun e => by nlinarith [sq_nonneg (x+y)],fun e => by rw [e] at h ⊢; nlinarith⟩,⟨?_,?_⟩⟩
  · intro a
    let c := fun t => (x*cos t-y*sin t,x*sin t+y*cos t)
    have z : c 0 = (x,y) := by simp [c]
    have cc : Continuous c := by unfold c; fun_prop
    have t : Tendsto c (𝓝 0) (𝓝[unitRing] (x,y)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by rw [← z]; exact cc.tendsto 0,Eventually.of_forall fun r => ?_⟩
      change (x*cos r-y*sin r)^2+(x*sin r+y*cos r)^2 = 1
      linear_combination (sin r^2+cos r^2)*h + sin_sq_add_cos_sq r
    have b : IsLocalExtr (fun r => (c r).1*(c r).2) 0 := by
      rcases a with a|a
      · left; simpa [IsMinFilter,IsMaxFilter,c] using t.eventually a
      · right; simpa [IsMinFilter,IsMaxFilter,c] using t.eventually a
    have d := b.hasDerivAt_eq_zero
      ((((hasDerivAt_cos 0).const_mul x).sub ((hasDerivAt_sin 0).const_mul y)).mul
        (((hasDerivAt_sin 0).const_mul x).add ((hasDerivAt_cos 0).const_mul y)))
    simp [c] at d; nlinarith
  intro e
  rcases eq_or_eq_neg_of_sq_eq_sq x y e with a|a
  · right
    filter_upwards [self_mem_nhdsWithin] with z hz
    change x*y ≥ z.1*z.2
    change z.1^2+z.2^2 = 1 at hz
    rw [a] at h ⊢
    nlinarith [sq_nonneg (z.1-z.2)]
  left
  filter_upwards [self_mem_nhdsWithin] with z hz
  change x*y ≤ z.1*z.2
  change z.1^2+z.2^2 = 1 at hz
  rw [a] at h ⊢
  nlinarith [sq_nonneg (z.1+z.2)]
abbrev CircleProductExtrema := @midterm_4_6_a

-- 571:3-7 Both extrema occur; simultaneous negation gives the antipodal point at each value.
theorem midterm_4_6_a_attained (s : ℝ) (k : s = 1 ∨ s = -1) :
    let a := s/√2
    (a,a) ∈ unitRing ∧ a*a = 1/2 ∧ (a,-a) ∈ unitRing ∧ a*(-a) = -1/2 := by
  intro a
  have e : a^2 = 1/2 := by
    unfold a; rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rcases k with rfl|rfl <;> norm_num
  simp only [unitRing,mem_setOf_eq,neg_sq,e]
  refine ⟨by norm_num,by nlinarith,by norm_num,by nlinarith⟩
abbrev DiagonalCircleAttainment := @midterm_4_6_a_attained

-- 571:8-11 Multipliers express the force balancing gravity in the constraint normals.
abbrev midterm_4_6_b := @exercise_8_7_12_b
abbrev IdealGravityReaction := @midterm_4_6_b

-- 571:8-11 For normalized gradients these coefficients are signed reaction strengths.
abbrev midterm_4_6_b_units := @exercise_8_7_12_c
abbrev NormalizedReactionStrengths := @midterm_4_6_b_units

end
end Zorich.MathematicalAnalysis1.Midterms
