import Zorich.MathematicalAnalysis1.Chapter06.Geometry
import Zorich.MathematicalAnalysis1.Chapter05.Oscillation
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped RealInnerProductSpace
variable {a b k m g R θ : ℝ}

-- 405:46-52 definition ConstantWork | Force paired with displacement, including noncollinear directions.
def p405_l46 (F d : Space) := ⟪F,d⟫

-- 405:55-59 example LiftingWork | Upward displacement along a unit direction in a uniform field.
theorem example_6_4_7 (e : Space) (u : ‖e‖ = 1) :
    p405_l46 ((m*g) • e) ((b-a) • e) = m*g*(b-a) := by
  simp [p405_l46,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,u,mul_comm]

-- 406:4-36 example HookeWork | External work, elastic work and the derivative of the potential.
theorem example_6_4_8 (h : a < b) {A : ℝ → ℝ → ℝ} (k : ℝ)
    (e : definition_6_2_1 A a b) (u : Between A (fun x => k*x) a b) :
    A a b = k*b^2/2-k*a^2/2 ∧ (∫ t in a..b, -k*t) = -A a b ∧
      ∀ x, HasDerivAt (fun t => k*t^2/2) (-(-k*x)) x := by
  rw [proposition_6_4_1 (corollary_6_1_1 h (by fun_prop)) e u,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id]
  refine ⟨by ring,by ring,fun x => ?_⟩
  convert! (((hasDerivAt_id' x).pow 2).const_mul k).div_const 2 using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring

-- 406:54-407:23 example ConservativeMotion | Unit mass gives (6.61–62); include the mass in the kinetic term for a general track.
theorem example_6_4_9 {s v z U f : ℝ → ℝ} (h : a ≤ b)
    (d : ∀ t ∈ Icc a b, HasDerivWithinAt s (v t) (Icc a b) t ∧
      HasDerivWithinAt v (z t) (Icc a b) t ∧ m*z t = f (s t) ∧ HasDerivAt U (-f (s t)) (s t)) :
    m*v b^2/2+U (s b) = m*v a^2/2+U (s a) := by
  let E := fun t => m*v t^2/2+U (s t)
  have D (t) (ht : t ∈ Icc a b) : HasDerivWithinAt E 0 (Icc a b) t := by
    obtain ⟨D,V,F,P⟩ := d t ht
    convert! (((V.pow 2).const_mul m).div_const 2).add (P.comp_hasDerivWithinAt t D) using 1
    rw [← F]; ring
  have H := integral_eq_sub_of_hasDerivAt_of_le (f := E) (f' := fun _ => 0) h
    (fun t ht => (D t ht).continuousWithinAt) (fun t ht => (D t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using H.symm)

-- 407:24-44 claim TimeBranch | On an open monotone branch choose the sign of v, never invert a turning point.
theorem p407_l24 (E U v : ℝ) (e : v^2/2+U = E) (h : v ≠ 0) :
    |v| = √(2*(E-U)) ∧ v⁻¹ = (if 0 < v then 1 else -1)/√(2*(E-U)) := by
  rw [show 2*(E-U) = v^2 by linarith,sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne h with l|l
  · simp [abs_of_neg l,not_lt.mpr l.le,one_div]
  · simp [abs_of_pos l,l,one_div]

-- 407:33-44 claim ElapsedTime | Integrate the inverse rate on a regular branch, for either orientation.
theorem p407_l33 {s v U : ℝ → ℝ} (E σ : ℝ) (h : a < b)
    (u : ∀ t ∈ Icc a b, HasDerivWithinAt s (v t) (Icc a b) t ∧ v t^2/2+U (s t) = E ∧
      ((σ = 1 ∧ 0 < v t) ∨ (σ = -1 ∧ v t < 0)))
    (c : ContinuousOn U (uIcc (s a) (s b))) :
    (∫ x in s a..s b, σ/√(2*(E-U x))) = b-a := by
  have cs : ContinuousOn s (Icc a b) := fun t ht => (u t ht).1.continuousWithinAt
  have M : MapsTo s (Icc a b) (uIcc (s a) (s b)) := by
    rcases (u a (left_mem_Icc.mpr h.le)).2.2 with l|l
    · have H := monotoneOn_of_deriv_nonneg (convex_Icc a b) cs (fun t ht =>
        (((u t (interior_subset ht)).1.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [((u t (interior_subset ht)).1.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
          rcases (u t (interior_subset ht)).2.2 with k|k <;> linarith)
      exact fun t ht => mem_uIcc_of_le (H (left_mem_Icc.mpr h.le) ht ht.1)
        (H ht (right_mem_Icc.mpr h.le) ht.2)
    · have H := antitoneOn_of_deriv_nonpos (convex_Icc a b) cs (fun t ht =>
        (((u t (interior_subset ht)).1.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [((u t (interior_subset ht)).1.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
          rcases (u t (interior_subset ht)).2.2 with k|k <;> linarith)
      exact fun t ht => mem_uIcc_of_ge (H ht (right_mem_Icc.mpr h.le) ht.2) (H (left_mem_Icc.mpr h.le) ht ht.1)
  let f := fun x => σ/√(2*(E-U x))
  have P : ContinuousOn f (uIcc (s a) (s b)) := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    obtain ⟨t,ht,rfl⟩ := intermediate_value_uIcc (a := a) (b := b) (by rwa [uIcc_of_le h.le]) hx
    rw [uIcc_of_le h.le] at ht
    obtain ⟨_,e,k⟩ := u t ht
    exact (sqrt_pos.mpr (by rcases k with k|k <;> nlinarith [k.2])).ne'
  have D (t) (ht : t ∈ Icc a b) : f (s t)*v t = 1 := by
    obtain ⟨_,e,k⟩ := u t ht
    have l : v t ≠ 0 := by rcases k with k|k <;> linarith
    have q := (p407_l24 _ _ _ e l).2
    have z : (if 0 < v t then (1:ℝ) else -1) = σ := by split <;> grind
    rw [z] at q
    unfold f; rw [← q,inv_mul_cancel₀ l]
  have V : ContinuousOn v (Icc a b) := by
    apply ((P.comp cs M).inv₀ (fun t ht => show f (s t) ≠ 0 from left_ne_zero_of_mul (show f (s t)*v t ≠ 0 by rw [D t ht]; norm_num))).congr
    intro t ht
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact D t ht)
  have J := integral_comp_mul_deriv'' (f := s) (f' := v) (g := f)
    (a := a) (b := b) (by rwa [uIcc_of_le h.le])
    (by rw [min_eq_left h.le,max_eq_right h.le]; intro t ht
        exact ((u t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (by rwa [uIcc_of_le h.le]) (by rw [uIcc_of_le h.le]; exact P.mono M.image_subset)
  simp only [Function.comp_def] at J
  rw [← J,integral_congr (show EqOn (fun t => f (s t)*v t) (fun _ => 1) (uIcc a b)
    by rw [uIcc_of_le h.le]; exact D)]; simp

-- 407:45-408:7 open p407_l45 | Read s as signed distance on the track. The printed magnitudes cannot equal the signed derivatives on a return leg; the force also needs division by m.
-- 407:45-408:7 counterexample ReturnLeg | A particle traversing a straight unit-speed track backwards has negative coordinate rate and positive speed.
theorem p407_l45_obstruction (t : ℝ) :
    HasDerivAt (fun x => -x) (-1) t ∧ (-1:ℝ) ≠ |-1| :=
  ⟨(hasDerivAt_id' t).neg,by norm_num⟩

-- 408:8-21 claim HeightDrop | Frictionless descent, released at rest. The normal constraint does no work.
theorem p408_l08 (hm : 0 < m) (h h₀ v : ℝ) (e : m*v^2/2+m*g*h = m*g*h₀) :
    v^2 = 2*g*(h₀-h) := by
  apply mul_left_cancel₀ hm.ne'; linear_combination 2*e

-- 408:28-409:18 claim CircularDescent | Figure 6.4: s=Rψ, height R(1−cos ψ); the squared speed gives (6.64).
theorem p408_l28 (ψ : ℝ) :
    2*g*(R*(1-cos (-θ))-R*(1-cos ψ)) =
      4*g*R*(sin (θ/2)^2-sin (ψ/2)^2) := by
  have D (x : ℝ) : cos x = 1-2*sin (x/2)^2 := by
    have e := cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at e; nlinarith [sin_sq_add_cos_sq (x/2)]
  rw [cos_neg,D θ,D ψ]; ring

-- 408:42-43 definition NaturalParameter | Footnote 9: arc length counted from the fixed origin.
def p408_l42 (r v : ℝ → Space) (a b : ℝ) :=
  Velocity r v (Icc a b) ∧ ∀ t ∈ Icc a b, p398_l43 v a t = t-a

-- 409:51-60 definition EllipticFirst | Legendre first-kind integral and its complete value K.
def p409_l51 (k φ : ℝ) := ∫ x in (0:ℝ)..φ, 1/√(1-k^2*sin x^2)
def ellipticK (k : ℝ) := p409_l51 k (π/2)

-- 409:61-72 claim SmallAnglePeriod | (6.67–68) The zero-modulus approximation to the period.
theorem p409_l61 : 4*√(R/g)*ellipticK 0 = 2*π*√(R/g) := by
  simp [ellipticK,p409_l51]; ring

-- 409:73-79 claim TurningSingularity | Before substitution the denominator tends to zero while remaining positive on the open half swing.
theorem p409_l73 (h : 0 < θ) (u : θ < π) :
    Tendsto (fun ψ => 1/√(sin (θ/2)^2-sin (ψ/2)^2)) (𝓝[<] θ) atTop := by
  simp only [one_div]
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (show Continuous (fun ψ : ℝ => √(sin (θ/2)^2-sin (ψ/2)^2))
    by fun_prop).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := θ) (s := Iio θ)),?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds h)] with ψ (l : ψ < θ) (p : 0 < ψ)
  have L := strictMonoOn_sin (show ψ/2 ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith)
    (show θ/2 ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith) (by linarith)
  exact sqrt_pos.mpr (by nlinarith [sin_pos_of_pos_of_lt_pi (show 0 < ψ/2 by linarith) (by linarith)])

-- 409:80-410:43 example ForceWork | Additivity and power bounds determine work along the given spatial trajectory.
theorem example_6_4_10 {r v : ℝ → Space} {F : Space → Space} {A : ℝ → ℝ → ℝ}
    (h : Proper (fun t => ⟪F (r t),v t⟫) a b) (k : definition_6_2_1 A a b)
    (d : Between A (fun t => ⟪F (r t),v t⟫) a b) :
    A a b = ∫ t in a..b, ⟪F (r t),v t⟫ := proposition_6_4_1 h k d

-- 410:44-83 claim AgainstGravity | Outward balancing field with coefficient C=GmM. Integrate the derivative of −C/r.
theorem p410_l44 {r v : ℝ → Space} (C : ℝ) (h : a < b) (u : Velocity r v (Icc a b))
    (n : ∀ t ∈ Icc a b, r t ≠ 0) :
    (∫ t in a..b, ⟪(C/‖r t‖^3) • r t,v t⟫) = C/‖r a‖-C/‖r b‖ := by
  have k : ContinuousOn r (Icc a b) := fun t ht => (u.2 t ht).continuousWithinAt
  have z (t) (ht : t ∈ Icc a b) := norm_ne_zero_iff.mpr (n t ht)
  let U := fun t => -C/‖r t‖
  have c : ContinuousOn U (Icc a b) := continuousOn_const.div k.norm z
  rw [show C/‖r a‖-C/‖r b‖ = U b-U a by unfold U; ring]
  apply integral_eq_sub_of_hasDerivAt_of_le h.le c
  · intro t ht
    have l := Ioo_subset_Icc_self ht
    have D := (u.2 t l).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have S := D.norm_sq.sqrt (pow_ne_zero 2 (z t l))
    simp only [sqrt_sq (norm_nonneg _)] at S
    convert! (hasDerivAt_const t (-C)).div S (z t l) using 1
    rw [real_inner_smul_left]; field_simp [z t l]; ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.le]
    exact ((continuousOn_const.div (k.norm.pow 3) (fun t ht => pow_ne_zero 3 (z t ht))).smul k).inner u.1

-- 410:77-80 open p410_l77 | The displayed endpoint order contradicts the negative primitive immediately above and the positive escape work on the next page.
-- 410:77-80 counterexample OutwardSign | C=1 and radii 1,2 give opposite nonzero values.
theorem p410_l77_obstruction : (1:ℝ)/1-1/2 ≠ 1/2-1/1 := by norm_num

-- 410:84-411:18 definition NewtonPotential | Positive potential per unit mass; outward work is the drop times m.
def p410_l84 (G M r : ℝ) := G*M/r

-- 411:13-18 claim SurfaceGravity | Eliminate GM using local g.
theorem p411_l13 {G M : ℝ} (h : 0 < R) (e : G*M/R^2 = g) (r : ℝ) :
    p410_l84 G M r = g*R^2/r := by rw [p410_l84,(div_eq_iff (by positivity)).mp e]

-- 411:19-36 claim EscapeWork | Work to infinity as a limit, not an additional finite endpoint.
theorem p411_l19 (h : 0 < R) :
    Tendsto (fun r : ℝ => m*(g*R^2/R-g*R^2/r)) atTop (𝓝 (m*g*R)) := by
  have H := (tendsto_const_nhds (x := g*R^2/R) |>.sub
    (tendsto_const_nhds (x := g*R^2) |>.div_atTop tendsto_id)).const_mul m
  convert! H using 2; field_simp <;> ring
abbrev ConstantWork := @p405_l46
abbrev LiftingWork := @example_6_4_7
abbrev HookeWork := @example_6_4_8
abbrev ConservativeMotion := @example_6_4_9
abbrev TimeBranch := @p407_l24
abbrev ElapsedTime := @p407_l33
abbrev ReturnLeg := @p407_l45_obstruction
abbrev HeightDrop := @p408_l08
abbrev CircularDescent := @p408_l28
abbrev NaturalParameter := @p408_l42
abbrev EllipticFirst := @p409_l51
abbrev SmallAnglePeriod := @p409_l61
abbrev TurningSingularity := @p409_l73
abbrev ForceWork := @example_6_4_10
abbrev AgainstGravity := @p410_l44
abbrev OutwardSign := @p410_l77_obstruction
abbrev NewtonPotential := @p410_l84
abbrev SurfaceGravity := @p411_l13
abbrev EscapeWork := @p411_l19
end
end Zorich.MathematicalAnalysis1.Chapter06
