import Bartle.RealAnalysis.Chapter06.DerivativeExercises

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04
variable {x : ℝ} {f : ℝ → ℝ}

theorem exercise_6_1_8_a (x : ℝ) :
    let g := fun t : ℝ => |t|+|t+1|
    (DifferentiableAt ℝ g x ↔ x ≠ -1 ∧ x ≠ 0) ∧ (x ≠ -1 → x ≠ 0 →
      HasDerivAt g (if x < -1 then -2 else if x < 0 then 0 else 2) x) := by
  dsimp
  have h := (hasDerivAt_id' x).add_const 1
  have D (a : x ≠ -1) (b : x ≠ 0) :
      HasDerivAt (fun t => |t|+|t+1|) (if x < -1 then -2 else if x < 0 then 0 else 2) x := by
    split_ifs with u v
    · convert (hasDerivAt_abs_neg (by linarith : x < 0)).add
        ((hasDerivAt_abs_neg (by linarith : x+1 < 0)).comp x h) using 1 <;> first | rfl | norm_num
    · convert (hasDerivAt_abs_neg v).add ((hasDerivAt_abs_pos
        (by grind : 0 < x+1)).comp x h) using 1 <;> first | rfl | norm_num
    convert (hasDerivAt_abs_pos (by grind : 0 < x)).add ((hasDerivAt_abs_pos
      (by grind : 0 < x+1)).comp x h) using 1 <;> first | rfl | norm_num
  refine ⟨⟨fun H => ⟨fun a => ?_,fun b => ?_⟩,fun ⟨a,b⟩ => (D a b).differentiableAt⟩,D⟩
  · subst x
    apply (shiftedCorner (-1) (-1)).mp _ rfl
    simpa [Pi.sub_def,sub_neg_eq_add] using H.sub (hasDerivAt_abs_neg (by norm_num : (-1:ℝ) < 0)).differentiableAt
  subst x
  exact not_differentiableAt_abs_zero (by simpa [Pi.sub_def] using H.sub (h.differentiableAt.abs (by norm_num)))

theorem exercise_6_1_8_b (x : ℝ) :
    (DifferentiableAt ℝ (fun t => 2*t+|t|) x ↔ x ≠ 0) ∧
    (x ≠ 0 → HasDerivAt (fun t => 2*t+|t|) (if x < 0 then 1 else 3) x) := by
  have h := (hasDerivAt_id' x).const_mul 2
  have D (a : x ≠ 0) : HasDerivAt (fun t => 2*t+|t|) (if x < 0 then 1 else 3) x := by
    rcases a.lt_or_gt with l|r
    · rw [if_pos l]; convert h.add (hasDerivAt_abs_neg l) using 1 <;> first | rfl | norm_num
    rw [if_neg r.not_gt]; convert h.add (hasDerivAt_abs_pos r) using 1 <;> first | rfl | norm_num
  refine ⟨⟨fun H a => ?_,fun a => (D a).differentiableAt⟩,D⟩
  subst x; exact not_differentiableAt_abs_zero (by simpa [Pi.sub_def] using H.sub h.differentiableAt)

theorem exercise_6_1_8_c (x : ℝ) : HasDerivAt (fun t => t*|t|) (2*|x|) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · convert (hasDerivAt_id' x).mul (hasDerivAt_abs_neg h) using 1
    all_goals first | rfl | (rw [abs_of_neg h]; ring)
  · simp only [abs_zero,mul_zero]
    apply flatBound (by simp)
    intro t
    by_cases ht : t = 0
    · simp [ht]
    rw [mul_comm,mul_div_cancel_right₀ _ ht,abs_abs]
  convert (hasDerivAt_id' x).mul (hasDerivAt_abs_pos h) using 1
  all_goals first | rfl | (rw [abs_of_pos h]; ring)

theorem exercise_6_1_8_d (x : ℝ) :
    (DifferentiableAt ℝ (fun t => |sin t|) x ↔ x ∉ range (fun n : ℤ => (n:ℝ)*π)) ∧
    (sin x ≠ 0 → HasDerivAt (fun t => |sin t|) ((SignType.sign (sin x):ℝ)*cos x) x) := by
  have D (h : sin x ≠ 0) := (hasDerivAt_abs h).comp x (Real.hasDerivAt_sin x)
  refine ⟨?_,D⟩
  change _ ↔ ¬ ∃ n : ℤ, (n:ℝ)*π = x
  rw [← Real.sin_eq_zero_iff]
  exact ⟨fun t z => by
    have c := (exercise_6_1_7 (Real.hasDerivAt_sin x) z).mp t
    nlinarith [sin_sq_add_cos_sq x],fun h => (D h).differentiableAt⟩

theorem p171_l31 : ∃ f : ℝ → ℝ, Continuous f ∧
    {x | ¬ DifferentiableAt ℝ f x}.Countable ∧ {x | ¬ DifferentiableAt ℝ f x}.Infinite := by
  refine ⟨fun t => |sin t|,continuous_sin.abs,?_⟩
  have e : {x | ¬ DifferentiableAt ℝ (fun t => |sin t|) x} = range (fun n : ℤ => (n:ℝ)*π) :=
    Set.ext fun x => by simp [(exercise_6_1_8_d x).1]
  rw [e]
  exact ⟨countable_range _,infinite_range_of_injective (fun m n h => by
    exact_mod_cast mul_right_cancel₀ pi_ne_zero h)⟩

theorem exercise_6_1_9_a (h : ∀ x, f (-x) = f x) (D : Differentiable ℝ f) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have E := (D (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  simp only [Function.comp_def,h,mul_neg,mul_one] at E
  linarith [E.unique (D x).hasDerivAt]

theorem exercise_6_1_9_b (h : ∀ x, f (-x) = -f x) (D : Differentiable ℝ f) (x : ℝ) :
    deriv f (-x) = deriv f x := by
  have E := (D (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  simp only [Function.comp_def,h,mul_neg,mul_one] at E
  exact neg_injective (E.unique (D x).hasDerivAt.neg)

abbrev fast (x : ℝ) := x^2*sin (1/x^2)
theorem hint_6_1_10 (x : ℝ) :
    HasDerivAt fast (2*x*sin (1/x^2)-(2/x)*cos (1/x^2)) x := by
  by_cases h : x = 0
  · subst x; simpa [fast] using damped (fun t => 1/t^2)
  have D := ((p170_l55 x).inv (pow_ne_zero 2 h)).sin
  simp only [Pi.inv_apply,← one_div] at D
  convert (p170_l55 x).mul D using 1
  all_goals first | rfl | (field_simp [h]; ring)

theorem exercise_6_1_10 : Differentiable ℝ fast ∧ ¬ BddBelow (deriv fast '' Icc (-1) 1) := by
  refine ⟨fun x => (hint_6_1_10 x).differentiableAt,?_⟩
  rintro ⟨b,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((|b|+1)^2/(2*π))
  let a := (n:ℝ)*(2*π)
  have p : (|b|+1)^2 < a := (div_lt_iff₀ (by positivity)).mp hn
  have q : 0 < a := lt_trans (by positivity) p
  have u : |b|+1 < √a := by nlinarith [sq_sqrt q.le,abs_nonneg b,sqrt_nonneg a]
  let t := 1/√a
  have e : 1/t^2 = a := by simp [t,div_pow,sq_sqrt q.le]
  have w : t ∈ Icc (-1:ℝ) 1 := ⟨by unfold t; linarith [show 0 < 1/√a by positivity],
    (div_le_iff₀ (by positivity)).mpr (by linarith [abs_nonneg b])⟩
  have H := h (mem_image_of_mem (deriv fast) w)
  have S : sin a = 0 := by simpa [a] using sin_add_nat_mul_two_pi 0 n
  have C : cos a = 1 := by simpa [a] using cos_add_nat_mul_two_pi 0 n
  rw [(hint_6_1_10 t).deriv,e,S,C,show 2/t = 2*√a by simp [t,div_div_eq_mul_div]] at H
  linarith [neg_le_abs b,abs_nonneg b]

theorem exercise_6_1_12_corrected {r : ℚ} (hr : 0 < r) {P : ℝ → ℝ}
    (p : ∀ x : ℝ, 0 < x → P x = x^(r:ℝ)) (b : ∀ x, |P x| ≤ |x|^(r:ℝ)) :
    DifferentiableAt ℝ (fun x => P x*sin (1/x)) 0 ↔ 1 < r := by
  let q := fun x : ℝ => P x*sin (1/x)/x
  have E (d : ℝ) : HasDerivAt (fun x => P x*sin (1/x)) d 0 ↔ Has univ 0 q d := by
    rw [← hasDerivWithinAt_univ,p170_l39]; simp [q]
  constructor
  · intro h
    have t := (E _).mp h.hasDerivAt
    have a := t.comp (alongPath (pathMono p115_l40.1 (subset_univ _)))
    have z : deriv (fun x => P x*sin (1/x)) 0 = 0 :=
      tendsto_nhds_unique a (constImage fun n _ => by simp [q, show sin (1/zeroPhase n) = 0 from p115_l40.2 n])
    rw [z] at t
    by_contra! l
    have u := t.comp (alongPath (pathMono p115_l42.1 (subset_univ _)))
    obtain ⟨n,hn,w,H⟩ := ((eventually_ge_atTop 1).and
      ((p115_l42.1.1.eventually (gt_mem_nhds zero_lt_one)).and
      (u.eventually (gt_mem_nhds zero_lt_one)))).exists
    have v : 0 < peakPhase n := (p115_l42.1.2 n hn).1
    have J := rpow_le_rpow_of_exponent_ge v (le_of_lt w) (show (r:ℝ) ≤ 1 by exact_mod_cast l)
    rw [rpow_one] at J
    change P _ * sin (1/peakPhase n) / peakPhase n < 1 at H
    rw [p _ v,show sin (1/peakPhase n) = 1 from p115_l42.2 n,mul_one,div_lt_iff₀ v,one_mul] at H
    exact H.not_ge J
  intro h
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h)
  apply ((E 0).mpr _).differentiableAt
  have T : Has univ 0 (fun x => |x|^((r:ℝ)-1)) 0 := by
    have lim := ((continuous_rpow_const a.le).comp continuous_abs).continuousAt (x := (0:ℝ))
    simpa [Function.comp_def, zero_rpow a.ne'] using lim.tendsto.mono_left (show approach univ 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply absSqueeze T
  filter_upwards [inputs univ 0] with x hx
  unfold q
  rw [abs_div,abs_mul,rpow_sub_one (abs_pos.mpr hx.2).ne']
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (b x)) (abs_nonneg _)

abbrev TwinCorners := @exercise_6_1_8_a
abbrev TiltedCorner := @exercise_6_1_8_b
abbrev SignedSquareDerivative := @exercise_6_1_8_c
abbrev FoldedSine := @exercise_6_1_8_d
abbrev CountablyManyCorners := @p171_l31
abbrev EvenDerivativeOdd := @exercise_6_1_9_a
abbrev OddDerivativeEven := @exercise_6_1_9_b
abbrev FastRippleSlope := @hint_6_1_10
abbrev UnboundedDerivative := @exercise_6_1_10
abbrev OscillatingFractionCriterion := @exercise_6_1_12_corrected

end
end Bartle.RealAnalysis.Chapter06
