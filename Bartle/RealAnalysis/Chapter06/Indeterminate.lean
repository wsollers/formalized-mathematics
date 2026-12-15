import Bartle.RealAnalysis.Chapter06.Hospital

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Filter Set Real Topology

abbrev RightZero (f : ℝ → ℝ) (L : ℝ) := Tendsto f (𝓝[>] 0) (𝓝 L)
abbrev AtZero (f : ℝ → ℝ) (L : ℝ) := Tendsto f (𝓝[≠] 0) (𝓝 L)
abbrev Tail (f : ℝ → ℝ) (L : ℝ) := Tendsto f atTop (𝓝 L)
theorem rightDeleted {a : ℝ} : 𝓝[>] a ≤ 𝓝[≠] a :=
  nhdsWithin_mono _ fun _ h => ne_of_gt h
theorem sineRatio : AtZero (fun t => sin t/t) 1 := by
  simpa only [slope_def_field,sin_zero,sub_zero,cos_zero,
    show slope sin 0 = fun t => (sin t-sin 0)/(t-0) from funext (slope_def_field _ _)]
    using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)

theorem rightSin : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < sin x :=
  (show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 π from Ioo_mem_nhdsGT pi_pos).mono
    fun _ h => sin_pos_of_pos_of_lt_pi h.1 h.2

theorem example_6_3_4_a : RightZero (fun x => sin x/√x) 0 ∧
    ¬ DifferentiableWithinAt ℝ sqrt (Ici 0) 0 := by
  have h : RightZero sqrt 0 := by
    simpa using ((continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  refine ⟨?_,?_⟩
  · have t := (sineRatio.mono_left rightDeleted).mul h
    rw [one_mul] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with x (p : 0 < x)
    field_simp; rw [sq_sqrt p.le]
  have e := p177_l35 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (uniqueDiffWithinAt_Ici 0)
    (show MapsTo (fun x : ℝ => x^2) (Ici 0) (Ici 0) from fun _ _ => mem_Ici.mpr (sq_nonneg _))
    (g := sqrt) (fun {_} h => sqrt_sq (mem_Ici.mp h)) (flatMonomial (by decide : 1 < 2)).hasDerivWithinAt
  simpa using e

theorem quadraticLimit {f D : ℝ → ℝ} (h : ∀ x, HasDerivAt f (D x) x) (z : f 0 = 0)
    (p : D 0 = 0) (d : HasDerivAt D 1 0) : AtZero (fun x => f x/x^2) (1/2) := by
  have u := quotientPoint p (show 2*(0:ℝ) = 0 by ring) d
    ((hasDerivAt_id' (0:ℝ)).const_mul 2) (by norm_num)
  rw [mul_one] at u
  exact p190_l50 (D := D) (E := fun t => 2*t)
    (eventually_mem_nhdsWithin.mono fun x hx => ⟨h x,p170_l55 x,mul_ne_zero two_ne_zero hx⟩)
    (by simpa [z] using (h 0).continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (by simpa using (p170_l55 0).continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) u

theorem example_6_3_4_b : AtZero (fun x => (1-cos x)/x^2) (1/2) :=
  quadraticLimit (D := sin) (fun x => by simpa using (Real.hasDerivAt_cos x).const_sub 1)
    (by simp) sin_zero (by simpa using Real.hasDerivAt_sin 0)

theorem example_6_3_4_c_i : AtZero (fun x => (exp x-1)/x) 1 := by
  simpa [show slope exp 0 = fun x => (exp x-exp 0)/(x-0) from funext (slope_def_field _ _)]
    using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)

theorem example_6_3_4_c_ii : AtZero (fun x => (exp x-1-x)/x^2) (1/2) :=
  quadraticLimit (D := fun t => exp t-1)
    (fun x => ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x))
    (by simp) (by simp) (by simpa using (Real.hasDerivAt_exp 0).sub_const 1)

theorem example_6_3_4_d : Tendsto (fun x => log x/(x-1)) (𝓝[≠] 1) (𝓝 1) := by
  simpa [show slope log 1 = fun x => (log x-log 1)/(x-1) from funext (slope_def_field _ _)]
    using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)

theorem p192_l79_counterexample :
    let L := (1:ℝ); let ε := (3/2:ℝ); let δ := (3/4:ℝ)
    let r := (1/10:ℝ); let s := (-7/10:ℝ); let z := (-11/10:ℝ)
    0 < L ∧ 0 < ε ∧ δ = min (min 1 ε) (ε/(|L|+1)) ∧ δ < 1 ∧
    0 < r ∧ r < δ ∧ |s| < δ ∧ (L-ε)*(1-r) < z-s ∧ z-s < (L+ε)*(1-r) ∧
      ¬ (L-ε)*(1-δ)-δ < z := by norm_num

theorem p192_l79_corrected {L ε δ r s z : ℝ} (p : 0 < ε) (q : ε < L)
    (h : 0 < r) (k : r < δ) (u : |s| < δ) (A : (L-ε)*(1-r) < z-s)
    (B : z-s < (L+ε)*(1-r)) : (L-ε)*(1-δ)-δ < z ∧ z < L+ε+δ := by
  obtain ⟨u₁,u₂⟩ := abs_lt.mp u
  constructor <;> nlinarith

theorem p193_l10_counterexample :
    let g := fun x : ℝ => x⁻¹
    let E := fun x : ℝ => -(x^2)⁻¹
    let D := fun x => 2*g x*E x
    (∀ x > 0, HasDerivAt (fun t => (g t)^2) (D x) x ∧ HasDerivAt g (E x) x ∧ E x ≠ 0) ∧
    Tendsto g (𝓝[>] 0) atTop ∧ Tendsto (fun x => D x/E x) (𝓝[>] 0) atTop ∧
    ∀ c : ℝ, 0 < c → ∃ x ∈ Ioo 0 c, 1/2 < g c/g x := by
  intro g E D
  have K (x : ℝ) (h : 0 < x) : E x ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h.ne'))
  have U : Tendsto g (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  refine ⟨fun x h => ⟨?_,hasDerivAt_inv h.ne',K x h⟩,U,?_,fun c p =>
    ⟨3*c/4,⟨by positivity,by linarith⟩,?_⟩⟩
  · simpa [D,g,E,Pi.pow_def] using (hasDerivAt_inv h.ne').pow 2
  · apply (U.const_mul_atTop (by norm_num : (0:ℝ) < 2)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_div_cancel_right₀ _ (K x hx)).symm
  unfold g
  rw [inv_div_inv]; field_simp; linarith

theorem p193_l10_corrected {g : ℝ → ℝ} {F : Filter ℝ} (v : Tendsto g F atTop)
    (b k : ℝ) (p : 0 < k) : ∀ᶠ x in F, |b/g x| < 1/2 ∧ 0 < k/g x ∧ k/g x < 1/2 := by
  have U := (vanishingConstant (.inl v) b).abs
  rw [abs_zero] at U
  filter_upwards [U.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    v.eventually (eventually_gt_atTop 0),(vanishingConstant (.inl v) k).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x w q h
  exact ⟨w,div_pos p q,h⟩

theorem example_6_3_6_a : Tail (fun t => log t/t) 0 :=
  exercise_6_2_16_c (D := fun t => t⁻¹) (fun _ p => Real.hasDerivAt_log p.ne') tendsto_inv_atTop_zero

theorem example_6_3_6_b : Tail (fun x => exp (-x)*x^2) 0 := by
  simpa [mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2

theorem example_6_3_6_c : RightZero (fun x => log (sin x)/log x) 1 := by
  refine theorem_6_3_5_a (.inr (.inr (.inl ⟨0,rfl⟩))) (D := fun x => cos x/sin x)
    (E := fun x => x⁻¹) ?_ (.inr Real.tendsto_log_nhdsGT_zero) ?_
  · filter_upwards [rightSin,self_mem_nhdsWithin] with x p (u : 0 < x)
    exact ⟨(Real.hasDerivAt_sin x).log p.ne',Real.hasDerivAt_log u.ne',inv_ne_zero u.ne'⟩
  have C : RightZero cos 1 := by
    simpa using (continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have U := C.div (sineRatio.mono_left rightDeleted) one_ne_zero
  simpa [Pi.div_def,div_div_eq_mul_div,div_inv_eq_mul,div_mul_eq_mul_div] using U

theorem reciprocalDifference {f D : ℝ → ℝ} (p : ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≠ 0)
    (h : ∀ x, HasDerivAt f (D x) x) (z : f 0 = 0) (u : D 0 = 1) (v : HasDerivAt D 0 0) :
    RightZero (fun x => 1/x-1/f x) 0 := by
  have r : AtZero (fun x => (f x-x)/x^2) 0 := by
    have w := quotientPoint (f := fun x => D x-1) (g := fun x : ℝ => 2*x) (sub_eq_zero.mpr u) (show 2*(0:ℝ) = 0 by ring)
      (v.sub_const 1) ((hasDerivAt_id' (0:ℝ)).const_mul 2) (by norm_num)
    simp only [zero_div] at w
    exact p190_l50 (D := fun x => D x-1) (E := fun x => 2*x)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨(h x).sub (hasDerivAt_id' x),p170_l55 x,
        mul_ne_zero two_ne_zero hx⟩)
      (by simpa [z,Pi.sub_def] using ((h 0).sub (hasDerivAt_id' 0)).continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      (by simpa using (p170_l55 0).continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) w
  have H := quotientPoint z (show id (0:ℝ) = 0 from rfl) (h 0) (hasDerivAt_id 0) one_ne_zero
  rw [u,div_one] at H
  have T := (r.div H one_ne_zero).mono_left rightDeleted
  rw [zero_div] at T
  apply T.congr'
  filter_upwards [p,self_mem_nhdsWithin] with x hx (k : 0 < x)
  simp only [Pi.div_apply,id]; field_simp

theorem example_6_3_7_a : RightZero (fun x => 1/x-1/sin x) 0 :=
  reciprocalDifference (rightSin.mono fun _ p => p.ne') Real.hasDerivAt_sin sin_zero cos_zero
    (by simpa using Real.hasDerivAt_cos 0)

theorem example_6_3_7_b : RightZero (fun x => x*log x) 0 := by
  simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

theorem positivePower {F : Filter ℝ} {u v : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ x in F, 0 < u x) (t : Tendsto (fun x => v x*log (u x)) F (𝓝 a)) :
    Tendsto (fun x => u x ^ v x) F (𝓝 (exp a)) :=
  ((continuous_exp.tendsto a).comp t).congr' (h.mono fun x hx => by simp [Function.comp_def,rpow_def_of_pos hx,mul_comm])

theorem example_6_3_7_c : RightZero (fun x : ℝ => x^x) 1 := by
  simpa [RightZero] using positivePower (F := 𝓝[>] (0:ℝ)) (u := id) (v := id) self_mem_nhdsWithin example_6_3_7_b

theorem largeBase {k : ℝ} (p : 0 < k) : RightZero (fun x => (1+k/x)^x) 1 := by
  have C : ContinuousAt (fun x => x * log (x+k)) 0 := by fun_prop (disch := positivity)
  have t : RightZero (fun x => x * log (x+k)) 0 := by simpa [RightZero] using C.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply (show exp 0 = 1 from exp_zero) ▸ positivePower
  · filter_upwards [self_mem_nhdsWithin] with x (h : 0 < x); positivity
  have U := t.sub example_6_3_7_b
  rw [sub_zero] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with x (q : 0 < x)
  rw [show 1+k/x = (x+k)/x by field_simp,log_div (by positivity) q.ne']; ring

theorem eulerPower {k : ℝ} (p : 0 < k) : Tail (fun x => (1+k/x)^x) (exp k) := by
  have T : Tendsto (fun x : ℝ => k/x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun _ h => div_pos p h⟩
  have W := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)
  have E := ((W.mono_left rightDeleted).comp T).const_mul k
  simp only [inv_one,mul_one] at E
  apply positivePower
  · filter_upwards [eventually_gt_atTop 0] with x h; positivity
  apply E.congr'
  filter_upwards [eventually_gt_atTop 0] with x h
  simp only [Function.comp_apply,smul_eq_mul,log_one,sub_zero]
  field_simp

theorem example_6_3_7_d : Tail (fun x => (1+1/x)^x) (exp 1) := eulerPower zero_lt_one
theorem example_6_3_7_e : RightZero (fun x => (1+1/x)^x) 1 := largeBase zero_lt_one

abbrev SineOverRoot := @example_6_3_4_a
abbrev CosineQuadratic := @example_6_3_4_b
abbrev ExponentialLinear := @example_6_3_4_c_i
abbrev ExponentialQuadratic := @example_6_3_4_c_ii
abbrev LogarithmicIncrement := @example_6_3_4_d
abbrev ReversedBound := @p192_l79_counterexample
abbrev PositiveLowerCoefficient := @p192_l79_corrected
abbrev FixedAnchorObstruction := @p193_l10_counterexample
abbrev FixedAnchorTail := @p193_l10_corrected
abbrev LogOverIdentity := @example_6_3_6_a
abbrev ExponentialBeatsSquare := @example_6_3_6_b
abbrev SineLogRatio := @example_6_3_6_c
abbrev ReciprocalSineDifference := @example_6_3_7_a
abbrev VanishingLogProduct := @example_6_3_7_b
abbrev SmallSelfPower := @example_6_3_7_c
abbrev ContinuousEulerLimit := @example_6_3_7_d
abbrev InfiniteBaseSmallExponent := @example_6_3_7_e

end
end Bartle.RealAnalysis.Chapter06
