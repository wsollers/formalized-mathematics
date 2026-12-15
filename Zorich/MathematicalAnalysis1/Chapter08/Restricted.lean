import Zorich.MathematicalAnalysis1.Chapter08.Multipliers

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Asymptotics
variable {m n k : ℕ}

-- 553:36-38 On the zero locus the Lagrangian equals the original objective, for any fixed multiplier.
theorem p553_l36 (f : Point n → ℝ) (F : Point n → Point m) (L : Module.Dual ℝ (Point m)) :
    EqOn (p549_l32 f F L) f {x | F x=0} := fun x h => by simp [p549_l32,show F x=0 from h]

-- 553:39-61 Fixing λ as in footnote 13 makes the differential of the Lagrangian vanish in every ambient direction, not just the feasible ones.
theorem p553_l39 (f : Point n → ℝ) (F : Point n → Point m) (L : Module.Dual ℝ (Point m)) (x : Point n)
    (h : DifferentiableAt ℝ f x) (k : DifferentiableAt ℝ F x) (u : ∀ v, fderiv ℝ f x v=L (fderiv ℝ F x v)) :
    HasFDerivAt (p549_l32 f F L) (0 : Point n →L[ℝ] ℝ) x := by
  convert! (p549_l44 h k L).1 using 1; ext v; simp [u]

private lemma strictLevel [NeZero n] (f L Q : Point n → ℝ) (F : Point n → Point m) (x : Point n)
    (s : F x=0) (same : EqOn L f {z | F z=0}) (d : DifferentiableAt ℝ F x) (e : secondModel L x Q)
    (c : Continuous Q) (q : ∀ (t : ℝ) u, Q (t • u)=t^2*Q u) (σ : ℝ) (a : |σ|=1)
    (p : ∀ u, fderiv ℝ F x u=0 → u≠0 → 0<σ*Q u) : p547_l44 f {z | F z=0} x σ := by
  let D := fderiv ℝ F x
  let B := fun u => ‖D u‖^2+max (σ*Q u) 0
  have bc : Continuous B := (D.continuous.norm.pow 2).add ((continuous_const.mul c).max continuous_const)
  have bq (t : ℝ) (u) : B (t • u)=t^2*B u := by
    simp only [B,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,q,mul_add]
    rw [mul_max_of_nonneg _ _ (sq_nonneg t),mul_zero,mul_left_comm σ]
  have bp (u) (h : u≠0) : 0<B u := by
    by_cases k : D u=0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_max_of_lt_left (p u k h))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr k)) (le_max_right _ _)
  obtain ⟨b,hb,w⟩ := p484_l55 bc bq bp
  let S := {z | F z=0}
  have near : Tendsto (fun y => y-x) (𝓝[S \ {x}] x) (𝓝 0) := by
    simpa using ((show Continuous (fun y => y-x) by fun_prop).tendsto x).mono_left
      (show 𝓝[S \ {x}] x ≤ 𝓝 x from nhdsWithin_le_nhds)
  refine ⟨s,?_⟩
  filter_upwards [near.eventually (e.bound (show 0<b/8 by positivity)),
    near.eventually ((hasFDerivAt_iff_isLittleO_nhds_zero.mp d.hasFDerivAt).bound (Real.sqrt_pos_of_pos (show 0<b/2 by positivity))),
    self_mem_nhdsWithin] with y hy hz h
  have k : F y=0 := h.1
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (show y≠x from h.2))
  have ht := mul_pos hb (sq_pos_of_pos hn)
  have l : ‖D (y-x)‖≤√(b/2)*‖y-x‖ := by simpa [D,s,k,norm_sub_rev (D x)] using hz
  have t := pow_le_pow_left₀ (norm_nonneg _) l 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at t
  have r := w (y-x);unfold B at r
  have low : b/2*‖y-x‖^2 ≤ σ*Q (y-x) := by
    rcases le_total 0 (σ*Q (y-x)) with u|u
    · rw [max_eq_left u] at r;nlinarith
    · rw [max_eq_right u] at r;nlinarith
  have eq : |σ*(f y-f x-Q (y-x)/2)|≤b/8*‖y-x‖^2 := by
    rw [abs_mul,a,one_mul];simpa [same k,same s,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖y-x‖ : ℝ))] using hy
  nlinarith [(abs_le.mp eq).1]

private lemma signOnLevel (f L Q : Point n → ℝ) (F : Point n → Point m) (x v : Point n)
    (s : F x=0) (same : EqOn L f {z | F z=0}) (c : Continuous Q) (q : ∀ (t : ℝ) u, Q (t • u)=t^2*Q u)
    (e : secondModel L x Q) (u : ContDiffAt ℝ 1 F x) (r : (fderiv ℝ F x).range=⊤)
    (j : fderiv ℝ F x v=0) (σ : ℝ) (a : |σ|=1) (p : 0<σ*Q v) :
    ¬ ∀ᶠ y in 𝓝[{z | F z=0}] x, σ*(f y-f x)≤0 := by
  intro bad
  obtain ⟨γ,z,d,h⟩ := p545_l33 F x v u r j
  let b := σ*Q v/(4*(‖v‖^2+1))
  have hb : 0<b := div_pos p (by positivity)
  have w : b*‖v‖^2<σ*Q v/2 := by
    have t : b*(4*(‖v‖^2+1))=σ*Q v := by unfold b;field_simp
    nlinarith
  have cone : ∀ᶠ y in 𝓝 v, b*‖y‖^2<σ*Q y/2 :=
    (isOpen_lt (show Continuous (fun y : Point n => b*‖y‖^2) by fun_prop)
      ((continuous_const.mul c).div_const 2)).mem_nhds w
  have t : Tendsto γ (𝓝[>] 0) (𝓝[{z | F z=0}] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(h.mono (fun y l => l.trans s)).filter_mono nhdsWithin_le_nhds⟩
    rw [← z];exact d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun y => γ y-x) (𝓝[>] 0) (𝓝 0) := by simpa using (t.mono_right nhdsWithin_le_nhds).sub_const x
  have dir : Tendsto (fun y : ℝ => y⁻¹ • (γ y-x)) (𝓝[>] 0) (𝓝 v) := by simpa [z] using d.tendsto_slope_zero_right
  obtain ⟨y,hb',hy,hc,k,hpos⟩ := ((t.eventually bad).and ((l.eventually (e.bound hb)).and
    ((dir.eventually cone).and ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)))).exists
  have pos : (0:ℝ)<y := hpos
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),mul_pow,q] at hc
  have bound : b*‖γ y-x‖^2<σ*Q (γ y-x)/2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (y⁻¹));convert! hc using 1 <;> ring
  have eq : |σ*(f (γ y)-f x-Q (γ y-x)/2)|≤b*‖γ y-x‖^2 := by
    rw [abs_mul,a,one_mul];simpa [same (k.trans s),same s,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖γ y-x‖ : ℝ))] using hy
  nlinarith [(abs_le.mp eq).1]

-- 553:10-35 Penalize transverse velocities for definiteness and realize the two opposite signs by feasible curves.
theorem theorem_8_7_2 [NeZero n] (f : Point n → ℝ) (F : Point n → Point m) (multiplier : Module.Dual ℝ (Point m)) (x : Point n)
    (s : F x=0) (c : ContDiffAt ℝ 2 f x) (u : ContDiffAt ℝ 2 F x) (r : (fderiv ℝ F x).range=⊤)
    (j : ∀ v, fderiv ℝ f x v=multiplier (fderiv ℝ F x v)) :
    let Q := fun v : Point n => ∑ i, ∑ k, p515_l51 (p549_l32 f F multiplier) x k i*v i*v k
    (∀ σ : ℝ, |σ|=1 → (∀ v, fderiv ℝ F x v=0 → v≠0 → 0<σ*Q v) → p547_l44 f {y | F y=0} x σ) ∧
    ∀ v w, fderiv ℝ F x v=0 → fderiv ℝ F x w=0 → Q v<0 → 0<Q w → ¬ IsLocalExtrOn f {y | F y=0} x := by
  intro Q
  let L := p549_l32 f F multiplier
  have lc : ContDiffAt ℝ 2 L x := c.sub (multiplier.toContinuousLinearMap.contDiff.contDiffAt.comp x u)
  have e : secondModel L x Q := p532_l21 L x lc (p553_l39 f F multiplier x (c.differentiableAt (by norm_num))
    (u.differentiableAt (by norm_num)) j).fderiv
  have cont : Continuous Q := by unfold Q;fun_prop
  have scale (t : ℝ) (v : Point n) : Q (t • v)=t^2*Q v := by
    simp only [Q,Finset.mul_sum,PiLp.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl;intros;apply Finset.sum_congr rfl;intros;ring
  have same := p553_l36 f F multiplier
  refine ⟨strictLevel f L Q F x s same (u.differentiableAt (by norm_num)) e cont scale,?_⟩
  have U : ContDiffAt ℝ 1 F x := u.of_le (by norm_num)
  rintro v w a b l h (lo|hi)
  · exact signOnLevel f L Q F x v s same cont scale e U r a (-1) (by norm_num) (by linarith)
      (lo.mono fun _ hy => by linarith)
  · exact signOnLevel f L Q F x w s same cont scale e U r b 1 (by norm_num) (by linarith)
      (hi.mono fun _ hy => by linarith)

-- 554:4-50 The parametrization displacement is O(‖t‖), and so is each of its coordinates.
theorem p554_l04 (g : Point k → Point n) (h : DifferentiableAt ℝ g 0) :
    (fun t => g t-g 0) =O[𝓝 0] (fun t => t) ∧ ∀ i, (fun t => g t i-g 0 i) =O[𝓝 0] (fun t => t) := by
  refine ⟨by simpa using h.isBigO_sub,fun i => ?_⟩
  simpa using (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (g 0) i).comp 0 h.hasFDerivAt).isBigO_sub)

-- 554:51-65 A symmetric off-diagonal Hessian applied to (1,0) gives zero, whereas repeating the first row gives one.
theorem p554_l51_obstruction : let Q := fun x y : ℝ => x*y+y*x
    let P := fun x y : ℝ => x*x+y*y
    Q 1 0≠P 1 0 := by norm_num

-- 554:66-74 For the pullback expansion, definiteness on the tangent range gives strict inequalities in the parameter chart.
theorem p554_l66 [NeZero k] (f : Point k → ℝ) (Q : Point n → ℝ) (A : Point k →L[ℝ] Point n)
    (e : secondModel f 0 (Q ∘ A)) (d : Function.Injective A) (c : Continuous Q) (h : ∀ (a : ℝ) v, Q (a • v) = a^2*Q v)
    (σ : ℝ) (s : |σ|=1) (u : ∀ v∈A.range, v≠0 → 0<σ*Q v) : ∀ᶠ t in 𝓝[≠] (0:Point k), 0<σ*(f t-f 0) := by
  simpa using theorem_8_4_6_a e (c.comp A.continuous) (by simp [h]) σ s
    (fun t ht => u _ ⟨t,rfl⟩ (fun j => ht (d (j.trans A.map_zero.symm))))

-- 554:69-74 Opposite signs on tangent vectors exclude a chart extremum for the pullback expansion.
theorem p554_l69 (f : Point k → ℝ) (Q : Point n → ℝ) (A : Point k →L[ℝ] Point n) (e : secondModel f 0 (Q ∘ A))
    (h : ∀ (a : ℝ) v, Q (a • v) = a^2*Q v) (u v : Point n) (a : u∈A.range) (b : v∈A.range)
    (l : Q u<0) (r : 0<Q v) : ¬IsLocalExtr f 0 := by
  obtain ⟨x,rfl⟩ := a; obtain ⟨y,rfl⟩ := b; exact theorem_8_4_6_b e (by simp [h]) x y l r

-- 554:75-555:8 The chart contraction has entries i and j; expanding both displacements gives the double parameter sum.
theorem p554_l51_corrected (A : Fin n → Fin k → ℝ) (t : Fin k → ℝ) (H : Fin n → Fin n → ℝ) (i j : Fin n) :
    H i j*(∑ a, A i a*t a)*(∑ b, A j b*t b)=∑ a, ∑ b, H i j*A i a*A j b*t a*t b := by
  simp_rw [Finset.mul_sum,Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intros; ring

-- 555:10-21 A form indefinite on the ambient plane may be positive definite after restriction to the horizontal tangent.
theorem p555_l10 (x : ℝ) (h : x≠0) : x^2-(0:ℝ)^2>0 ∧ (0:ℝ)^2-1^2 < 0 := by constructor <;> nlinarith [sq_pos_of_ne_zero h]

-- 555:22-44 For x²−y²+z² on 2x−y=3 the unique stationary quadruple is (2,1,0,2).
theorem example_8_7_10 (x y z l : ℝ) : (2*x-2*l=0 ∧ -2*y+l=0 ∧ 2*z=0 ∧ 2*x-y-3=0) ↔ x=2 ∧ y=1 ∧ z=0 ∧ l=2 := by
  constructor <;> rintro ⟨a,b,c,d⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

-- 555:45-556:18 Exact restriction to the plane is 3−3u²+v²; either sign occurs on arbitrarily short axes.
theorem p555_l45 (u v : ℝ) : (2+u)^2-(1+2*u)^2+v^2=3-3*u^2+v^2 ∧
    (∀ t : ℝ, t≠0 → (2+t)^2-(1+2*t)^2<3 ∧ 3<(2:ℝ)^2-1^2+t^2) := by
  refine ⟨by ring,fun t h => ?_⟩; constructor <;> nlinarith [sq_pos_of_ne_zero h]

-- 556:19-38 Deleting the third coordinate leaves negative curvature; (2,1) is the unique global maximizer.
theorem example_8_7_11 (x y : ℝ) (h : 2*x-y=3) : x^2-y^2 ≤ 3 ∧ (x^2-y^2=3 ↔ x=2 ∧ y=1) := by
  have k : y=2*x-3 := by linarith
  rw [k]; refine ⟨by nlinarith [sq_nonneg (x-2)],?_⟩
  constructor
  · intro e; have : (x-2)^2 = 0 := by nlinarith
    constructor <;> linarith [sq_eq_zero_iff.mp this]
  · rintro ⟨e,_⟩; rw [e];norm_num

-- 556:43-557:35 For (x,y)=(au,bv) with u²+v²=1, the stationary system forces a single active axis and multiplier its squared length.
theorem example_8_7_12 (a b u v l : ℝ) (p : 0<a) (h : a<b) (k : u^2+v^2=1) (s : (a^2-l)*u=0) (t : (b^2-l)*v=0) :
    (l=a^2 ∧ v=0 ∧ |u|=1) ∨ (l=b^2 ∧ u=0 ∧ |v|=1) := by
  rcases mul_eq_zero.mp s with s|s <;> rcases mul_eq_zero.mp t with t|t
  · nlinarith
  · exact .inl ⟨by linarith,t,by nlinarith [sq_abs u,abs_nonneg u]⟩
  · exact .inr ⟨by linarith,s,by nlinarith [sq_abs v,abs_nonneg v]⟩
  · simp [s,t] at k

-- 557:36-72 The exact global gaps factor as the definite restricted quadratic terms at the two pairs of endpoints.
theorem p557_l36 (a b u v : ℝ) (p : 0<a) (h : a<b) (k : u^2+v^2=1) :
    (a*u)^2+(b*v)^2-a^2=(b^2-a^2)*v^2 ∧ b^2-((a*u)^2+(b*v)^2)=(b^2-a^2)*u^2 ∧
    0<b^2-a^2 ∧ 0<1-a^2/b^2 ∧ 1-b^2/a^2<0 := by
  have q : 0<b := by linarith
  refine ⟨by linear_combination a^2*k,by linear_combination -b^2*k,by nlinarith,?_,?_⟩ <;> field_simp <;> nlinarith

-- 557:73-558:8 For position (x,y), velocity (u,v) and acceleration (r,s) the second derivative of the squared norm contains the acceleration term in addition to the Hessian.
theorem remark_8_7 (x y : ℝ → ℝ) (t u v r s : ℝ) (h : HasDerivAt x u t) (k : HasDerivAt y v t)
    (a : HasDerivAt (deriv x) r t) (b : HasDerivAt (deriv y) s t) :
    HasDerivAt (fun t => 2*x t*deriv x t+2*y t*deriv y t) (2*(u^2+v^2)+2*(x t*r+y t*s)) t := by
  convert! ((h.const_mul 2).mul a).add ((k.const_mul 2).mul b) using 1;rw [h.deriv,k.deriv];ring

-- 558:9-45 Three distinct positive semiaxes give six stationary points, each associated with its squared length.
theorem example_8_7_13 (a b c u v w l : ℝ) (p : 0<a) (h : a<b) (j : b<c) (k : u^2+v^2+w^2=1)
    (s : (a^2-l)*u=0) (t : (b^2-l)*v=0) (r : (c^2-l)*w=0) :
    (l=a^2 ∧ v=0 ∧ w=0 ∧ |u|=1) ∨ (l=b^2 ∧ u=0 ∧ w=0 ∧ |v|=1) ∨ (l=c^2 ∧ u=0 ∧ v=0 ∧ |w|=1) := by
  have q : 0<b := by linarith
  rcases mul_eq_zero.mp s with s|s <;> rcases mul_eq_zero.mp t with t|t <;> rcases mul_eq_zero.mp r with r|r
  all_goals try nlinarith
  · exact .inl ⟨by linarith,t,r,by nlinarith [sq_abs u,abs_nonneg u]⟩
  · exact .inr (.inl ⟨by linarith,s,r,by nlinarith [sq_abs v,abs_nonneg v]⟩)
  · exact .inr (.inr ⟨by linarith,s,t,by nlinarith [sq_abs w,abs_nonneg w]⟩)

-- 558:46-80 Case a: at the two shortest-axis endpoints the displacement cost is positive except for the opposite endpoint.
theorem p558_l46 (a b c u v w : ℝ) (p : 0<a) (h : a<b) (j : b<c) (k : u^2+v^2+w^2=1) :
    (a*u)^2+(b*v)^2+(c*w)^2-a^2=(b^2-a^2)*v^2+(c^2-a^2)*w^2 ∧ 0<b^2-a^2 ∧ 0<c^2-a^2 := by
  exact ⟨by linear_combination a^2*k,by nlinarith,by nlinarith⟩

-- 558:81-93 Case b: two meridian sections through each middle-axis endpoint have opposite changes in squared distance.
theorem p558_l81 (a b c s t : ℝ) (p : 0<a) (h : a<b) (j : b<c) (k : s^2+t^2=1) (l : s≠0) :
    (a*s)^2+(b*t)^2<b^2 ∧ b^2<(c*s)^2+(b*t)^2 := by
  have : 0<b := by linarith
  simpa [mul_pow] using p551_l53 (a^2) (b^2) (c^2) s t (by nlinarith) (by nlinarith) k l

-- 558:94-112 Case c: the longest-axis value is globally maximal with equality exactly on that axis.
theorem p558_l94 (a b c u v w : ℝ) (p : 0<a) (h : a<b) (j : b<c) (k : u^2+v^2+w^2=1) :
    c^2-((a*u)^2+(b*v)^2+(c*w)^2)=(c^2-a^2)*u^2+(c^2-b^2)*v^2 ∧ 0<c^2-a^2 ∧ 0<c^2-b^2 := by
  have : 0<b := by linarith
  exact ⟨by linear_combination -c^2*k,by nlinarith,by nlinarith⟩

abbrev ConstrainedSecondVariation := @theorem_8_7_2
abbrev CoincidingRestriction := @p553_l36
abbrev FixedMultiplierStationary := @p553_l39
abbrev ParameterBound := @p554_l04
abbrev RepeatedRowFailure := @p554_l51_obstruction
abbrev ChartDefinite := @p554_l66
abbrev ChartIndefinite := @p554_l69
abbrev TangentContraction := @p554_l51_corrected
abbrev RestrictedSignOnly := @p555_l10
abbrev StationaryPlane := @example_8_7_10
abbrev PlaneSaddle := @p555_l45
abbrev LineMaximum := @example_8_7_11
abbrev EllipseCandidates := @example_8_7_12
abbrev EllipseExtremalGaps := @p557_l36
abbrev ObjectiveAcceleration := @remark_8_7
abbrev EllipsoidCandidates := @example_8_7_13
abbrev EllipsoidShortAxis := @p558_l46
abbrev EllipsoidIntermediateAxis := @p558_l81
abbrev EllipsoidLongAxis := @p558_l94

end
end Zorich.MathematicalAnalysis1.Chapter08
