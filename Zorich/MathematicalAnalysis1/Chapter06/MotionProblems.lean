import Zorich.MathematicalAnalysis1.Chapter06.Energy

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Real MeasureTheory intervalIntegral
variable {x y a b r v R m g : ℝ}

-- 411:38-40 exercise ForceWell | Figure 6.5 interpreted on any compact portion containing the zero: falling potential then rising potential.
theorem exercise_6_4_1_a {F U : ℝ → ℝ} (h : a < x) (k : x < b)
    (D : ∀ t ∈ Icc a b, HasDerivAt U (-F t) t) (z : F x = 0)
    (L : ∀ t ∈ Ioo a x, 0 < F t) (P : ∀ t ∈ Ioo x b, F t < 0) :
    deriv U x = 0 ∧ StrictAntiOn U (Icc a x) ∧ StrictMonoOn U (Icc x b) := by
  have c : ContinuousOn U (Icc a b) := fun t ht => (D t ht).continuousAt.continuousWithinAt
  refine ⟨by rw [(D x ⟨h.le,k.le⟩).deriv,z,neg_zero],
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (c.mono (Icc_subset_Icc_right k.le)) ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (c.mono (Icc_subset_Icc_left h.le)) ?_⟩
  · rw [interior_Icc]; intro t ht
    rw [(D t ⟨ht.1.le,ht.2.le.trans k.le⟩).deriv]; exact neg_neg_of_pos (L t ht)
  rw [interior_Icc]; intro t ht
  rw [(D t ⟨h.le.trans ht.1.le,ht.2.le⟩).deriv]; exact neg_pos.mpr (P t ht)

-- 411:41-41 exercise ReversedPotential | Reflection in a horizontal line; the vertical origin is arbitrary.
theorem exercise_6_4_1_b {F U : ℝ → ℝ} (C : ℝ) (h : HasDerivAt U (-F x) x) :
    HasDerivAt (fun t => C-U t) (-(-F x)) x := h.const_sub C

-- 411:42-44 exercise StabilityBarrier | The original field has a strict well. For each left/right boundary, sub-barrier energy prevents contact, whereas the reflected potential has a strict maximum.
theorem exercise_6_4_1_c {U : ℝ → ℝ} (h : a < x) (k : x < b) (L : StrictAntiOn U (Icc a x))
    (P : StrictMonoOn U (Icc x b)) :
    U x < min (U a) (U b) ∧ max (-U a) (-U b) < -U x ∧
    ∀ t E K, E < min (U a) (U b) → 0 ≤ K → K+U t = E → t ≠ a ∧ t ≠ b := by
  have l := L (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  have u := P (left_mem_Icc.mpr k.le) (right_mem_Icc.mpr k.le) k
  refine ⟨lt_min l u,max_lt (neg_lt_neg l) (neg_lt_neg u),?_⟩
  intro t E K e q p
  have B := lt_min_iff.mp e
  constructor <;> rintro rfl <;> linarith

-- 411:45-47 exercise EscapeSpeed | The smallest nonnegative speed meeting the escape energy budget.
theorem exercise_6_4_2 (hm : 0 < m) (hg : 0 < g) (hr : 0 < R) (hv : 0 ≤ v) :
    m*g*R ≤ m*v^2/2 ↔ √(2*g*R) ≤ v := by
  rw [sqrt_le_iff]; constructor
  · intro k; exact ⟨hv,le_of_mul_le_mul_left (by nlinarith) hm⟩
  · rintro ⟨_,k⟩; nlinarith [mul_le_mul_of_nonneg_left k hm.le]

-- 412:5-7 exercise PendulumEquation | Project vertical acceleration on the unit tangent (cos φ,sin φ) and use s=Rφ.
theorem exercise_6_4_3_a (φ α : ℝ) (hm : 0 < m)
    (newton : m*(R*α) = 0*cos φ+(-m*g)*sin φ) : R*α = -g*sin φ := by
  apply mul_left_cancel₀ hm.ne'; linarith

-- 412:8-9 exercise LinearPendulum | Linearize sin φ by φ. Release from −θ at rest.
theorem exercise_6_4_3_b (hr : 0 < R) (hg : 0 < g) (θ : ℝ) :
    let w := √(g/R)
    Chapter05.p319_l28 R g 0 (Chapter05.p320_l43 w (-θ) 0) (Chapter05.waveRate w (-θ) 0) ∧
    Chapter05.p320_l43 w (-θ) 0 0 = -θ ∧ Chapter05.waveRate w (-θ) 0 0 = 0 := by
  simpa using Chapter05.p320_l70 hr hg (-θ) 0

-- 412:10-11 exercise LinearPeriod | The period of the nontrivial cosine motion agrees with the zero-modulus elliptic result.
theorem exercise_6_4_3_c (hr : 0 < R) (hg : 0 < g) (θ : ℝ) :
    Function.Periodic (Chapter05.p320_l43 (√(g/R)) (-θ) 0) (4*√(R/g)*ellipticK 0) := by
  rw [p409_l61]
  have E : √(g/R)*√(R/g) = 1 := by
    rw [← sqrt_mul (by positivity),show g/R*(R/g) = 1 by field_simp,sqrt_one]
  intro t
  simp only [Chapter05.p320_l43,zero_mul,add_zero,mul_add]
  rw [show √(g/R)*(2*π*√(R/g)) = 2*π by linear_combination 2*π*E,cos_add_two_pi]

-- 412:10-11 exercise FirstLinearPeriod | A shorter period would give cosine one strictly between zero and 2π.
theorem exercise_6_4_3_c_least (hr : 0 < R) (hg : 0 < g) {θ T : ℝ} (n : θ ≠ 0) (t : 0 < T)
    (P : Function.Periodic (Chapter05.p320_l43 (√(g/R)) (-θ) 0) T) :
    4*√(R/g)*ellipticK 0 ≤ T := by
  rw [p409_l61]
  have E : √(g/R)*√(R/g) = 1 := by
    rw [← sqrt_mul (by positivity),show g/R*(R/g) = 1 by field_simp,sqrt_one]
  have C : cos (√(g/R)*T) = 1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr n)
    simpa [Chapter05.p320_l43] using P 0
  by_contra! u
  have A : 0 < √(g/R)*T := by positivity
  have B : √(g/R)*T < 2*π := by
    apply (mul_lt_mul_of_pos_left u (show 0 < √(g/R) by positivity)).trans_eq
    linear_combination 2*π*E
  exact A.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) B).mp C)
abbrev FirstLinearPeriod := @exercise_6_4_3_c_least

def wheel (r θ : ℝ) := (r*(θ+sin θ),r*(1+cos θ))

-- 412:12-16 exercise RollingWheel | No slip fixes θ=vt/r; subtract the moving center to obtain a clockwise-rotated radius.
theorem exercise_6_4_4_a (hr : 0 < r) (t : ℝ) :
    wheel r 0 = (0,2*r) ∧ wheel r (v*t/r) =
      (v*t+r*sin (v*t/r),r+r*cos (v*t/r)) := by
  simp [wheel,mul_add,hr.ne',mul_div_cancel₀,mul_comm,mul_left_comm,add_comm] <;> field_simp <;> ring

-- 412:17-17 exercise CycloidVelocity | Both components with clock time as parameter.
theorem exercise_6_4_4_b (hr : 0 < r) (t : ℝ) :
    HasDerivAt (fun s => (wheel r (v*s/r)).1) (v*(1+cos (v*t/r))) t ∧
    HasDerivAt (fun s => (wheel r (v*s/r)).2) (-v*sin (v*t/r)) t := by
  have d := ((hasDerivAt_id' t).const_mul v).div_const r
  constructor
  · convert! (d.add d.sin).const_mul r using 1; field_simp <;> ring
  convert! (d.cos.const_add 1).const_mul r using 1; field_simp <;> ring

-- 412:18-18 exercise CycloidArches | Contacts, crest, symmetry, and horizontal repeat.
theorem exercise_6_4_4_c (θ : ℝ) :
    wheel r (-π) = (-π*r,0) ∧ wheel r π = (π*r,0) ∧ wheel r 0 = (0,2*r) ∧
    wheel r (-θ) = (-(wheel r θ).1,(wheel r θ).2) ∧
    wheel r (θ+2*π) = ((wheel r θ).1+2*π*r,(wheel r θ).2) := by
  simp [wheel,sin_add_two_pi,cos_add_two_pi]; all_goals (repeat' constructor) <;> ring <;> simp

lemma cycloid_speed (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (-π) π) :
    √((r*(1+cos t))^2+(-r*sin t)^2) = 2*r*cos (t/2) := by
  have c := cos_nonneg_of_mem_Icc (x := t/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have e : cos t = 2*cos (t/2)^2-1 := by simpa only [show 2*(t/2)=t by ring] using cos_two_mul (t/2)
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  linear_combination r^2 * sin_sq_add_cos_sq t + 2*r^2*e

-- 412:19-20 exercise CycloidLength | Angle from −π to π covers precisely one arch.
theorem exercise_6_4_4_d (hr : 0 < r) :
    planeLength (fun t => r*(1+cos t)) (fun t => -r*sin t) (-π) π = 8*r := by
  have d (t : ℝ) : HasDerivAt (fun x => 4*r*sin (x/2)) (2*r*cos (t/2)) t := by
    convert! (((hasDerivAt_id' t).div_const 2).sin).const_mul (4*r) using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring
  unfold planeLength
  rw [integral_congr (show EqOn _ (fun t => 2*r*cos (t/2)) (uIcc (-π) π) by
    rw [uIcc_of_le (neg_le_self pi_pos.le)]; exact fun t ht => cycloid_speed hr ht),
    integral_eq_sub_of_hasDerivAt (fun t _ => d t) ((show Continuous (fun t : ℝ => 2*r*cos (t/2)) by fun_prop).intervalIntegrable _ _)]
  rw [neg_div,sin_neg,sin_pi_div_two]; ring

-- 412:21-25 exercise CycloidHeight | Invert the arch: height is quadratic in signed arc length, so its potential is harmonic with stiffness mg/(4r).
theorem exercise_6_4_4_e_height (hr : 0 < r) (t : ℝ) :
    r*(1-cos t) = (4*r*sin (t/2))^2/(8*r) ∧
    HasDerivAt (fun z => 4*r*sin (z/2)) (2*r*cos (t/2)) t := by
  constructor
  · rw [show cos t = 1-2*sin (t/2)^2 by have eq := cos_two_mul (t/2); rw [show 2*(t/2)=t by ring] at eq; nlinarith [sin_sq_add_cos_sq (t/2)]]
    field_simp <;> ring
  convert! (((hasDerivAt_id' t).div_const 2).sin).const_mul (4*r) using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring


-- 413:12-22 exercise BuffonNeedle | For each angle the crossing strip has width ℓ sin θ in a cell of width h. Divide its area by πh and invert the probability.
theorem exercise_6_4_6 {ℓ h : ℝ} (u : 0 < ℓ) (k : ℓ < h) :
    let p := (∫ θ in (0:ℝ)..π, ℓ*sin θ)/(π*h)
    (∀ θ ∈ Icc (0:ℝ) π, ℓ*sin θ ∈ Icc 0 h) ∧ p = 2*ℓ/(π*h) ∧ π = 2*ℓ/(p*h) := by
  intro p
  have H : p = 2*ℓ/(π*h) := by unfold p; rw [intervalIntegral.integral_const_mul,integral_sin]; simp; ring
  refine ⟨fun θ ht => ⟨mul_nonneg u.le (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2),
    (mul_le_of_le_one_right u.le (sin_le_one θ)).trans k.le⟩,H,?_⟩
  have := u.trans k
  rw [H]; field_simp [pi_pos.ne']
abbrev ForceWell := @exercise_6_4_1_a
abbrev ReversedPotential := @exercise_6_4_1_b
abbrev StabilityBarrier := @exercise_6_4_1_c
abbrev EscapeSpeed := @exercise_6_4_2
abbrev PendulumEquation := @exercise_6_4_3_a
abbrev LinearPendulum := @exercise_6_4_3_b
abbrev LinearPeriod := @exercise_6_4_3_c
abbrev RollingWheel := @exercise_6_4_4_a
abbrev CycloidVelocity := @exercise_6_4_4_b
abbrev CycloidArches := @exercise_6_4_4_c
abbrev CycloidLength := @exercise_6_4_4_d
abbrev CycloidHeight := @exercise_6_4_4_e_height
abbrev BuffonNeedle := @exercise_6_4_6
end
end Zorich.MathematicalAnalysis1.Chapter06
