import Bartle.RealAnalysis.Chapter06.Indeterminate
import Bartle.RealAnalysis.Chapter05.DenseBranches

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open scoped Classical
open Filter Set Real Topology Chapter04 Chapter05
variable {f g : ℝ → ℝ} {F : Filter ℝ} {A B C : ℝ}

theorem exercise_6_3_1 [F.NeBot] (u : Tendsto f F (𝓝 A)) (v : Tendsto g F (𝓝 B))
    (h : ∀ᶠ x in F, g x ≠ 0) (w : Tendsto (fun x => f x/g x) F (𝓝 C)) :
    A = B*C ∧ (B = 0 → A = 0) := by
  have e := tendsto_nhds_unique u ((v.mul w).congr' (h.mono fun x hx => mul_div_cancel₀ _ hx))
  exact ⟨e,fun z => by simpa [z] using e⟩

theorem exercise_6_3_2 (u : Tendsto f F (𝓝 A)) (v : Tendsto g F (𝓝 0))
    (h : ∀ᶠ x in F, 0 < g x) :
    (0 < A → Tendsto (fun x => f x/g x) F atTop) ∧
    (A < 0 → Tendsto (fun x => f x/g x) F atBot) := by
  have W := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨v,h⟩)
  constructor
  · intro p
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using W.atTop_mul_pos p u
  intro p
  simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using
    tendsto_neg_atTop_atBot.comp (W.atTop_mul_pos (neg_pos.mpr p) u.neg)

theorem exercise_6_3_3 :
    DifferentiableOn ℝ ripple (Icc 0 1) ∧ DifferentiableOn ℝ (fun x : ℝ => x^2) (Icc 0 1) ∧
    (∀ x ∈ Ioc (0:ℝ) 1, 0 < x^2) ∧ RightZero ripple 0 ∧ RightZero (fun x => x^2) 0 ∧
    ¬ ∃ L, RightZero (fun x => ripple x/x^2) L := by
  refine ⟨p176_l42.1.differentiableOn,fun x _ => (p170_l55 x).differentiableAt.differentiableWithinAt,
    fun _ h => pow_pos h.1 _,by simpa [RightZero,ripple] using (example_6_1_7_e 0).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds),by simpa using (p170_l55 0).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds),?_⟩
  rintro ⟨L,h⟩
  have B : NoLimit (Ioi 0) 0 waves := p115_l24 p115_l40.1 p115_l42.1
    (constImage fun n _ => p115_l40.2 n) (constImage fun n _ => p115_l42.2 n) zero_ne_one
  apply B
  refine ⟨L,(h.mono_left (nhdsWithin_mono _ diff_subset)).congr' ?_⟩
  filter_upwards [inputs (Ioi 0) 0] with x hx
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hx.2)

theorem hint_6_3_4 (x : ℝ) (h : x ≠ 0) : ¬ DifferentiableAt ℝ rationalSquare x := by
  have e : rationalSquare = splitRat (fun x => x^2) (fun _ => 0) := by
    funext y
    by_cases h : ∃ q : ℚ, (q:ℝ) = y
    · have n : ¬ Irrational y := fun hy => hy h
      simp [rationalSquare,splitRat,h,n]
    · have n : Irrational y := h
      simp [rationalSquare,splitRat,h,n]
  rw [e]
  exact fun q => pow_ne_zero 2 h ((branchTest (f := fun t : ℝ => t^2) (g := fun _ => 0) (by fun_prop) continuousAt_const).mp q.continuousAt)

theorem exercise_6_3_4 : AtZero (fun x => rationalSquare x/sin x) 0 := by
  have R : RightZero (fun x => rationalSquare x/sin x) 0 := by
    simpa using theorem_6_3_1 pi_pos (by simp [rationalSquare] : rationalSquare 0 = 0) sin_zero
      (fun t h => (sin_pos_of_pos_of_lt_pi h.1 h.2).ne') exercise_6_1_4.hasDerivWithinAt
      (Real.hasDerivAt_sin 0).hasDerivWithinAt (by simp)
  have N : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ h => mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp h))⟩
    simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 0))
  unfold AtZero
  rw [← nhdsLT_sup_nhdsGT]
  refine tendsto_sup.mpr ⟨?_,R⟩
  have E (x : ℝ) : rationalSquare (-x) = rationalSquare x := by
    have v : (∃ q : ℚ, (q:ℝ) = -x) ↔ ∃ q : ℚ, (q:ℝ) = x := by
      constructor <;> rintro ⟨q,h⟩ <;> exact ⟨-q,by push_cast; linarith⟩
    unfold rationalSquare; by_cases q : ∃ r : ℚ, (r:ℝ) = x <;> simp_all only [if_pos,if_neg,even_two.neg_pow]
  simpa [Function.comp_def,E,sin_neg,div_neg] using (R.comp N).neg

theorem exercise_6_3_5 : AtZero (fun x => ripple x/sin x) 0 ∧
    NoLimit {0}ᶜ 0 (fun x => deriv ripple x/cos x) := by
  refine ⟨by
    simpa using quotientPoint (by simp [ripple]) sin_zero (example_6_1_7_e 0)
      (Real.hasDerivAt_sin 0) (by simp),?_⟩
  rintro ⟨L,t⟩
  have w := continuous_cos.continuousAt.tendsto.comp (inputLim {0}ᶜ 0)
  apply p176_l42.2.1
  refine ⟨_,(t.mul w).congr' ?_⟩
  filter_upwards [w.eventually_ne (by simp : cos 0 ≠ 0)] with x hx
  exact div_mul_cancel₀ _ hx

theorem exercise_6_3_6_a : RightZero (fun x => log (x+1)/sin x) 1 := by
  simpa using (quotientPoint (by simp) sin_zero (((hasDerivAt_id' (0:ℝ)).add_const 1).log
    (by norm_num)) (Real.hasDerivAt_sin 0) (by simp)).mono_left rightDeleted
theorem exercise_6_3_6_b : RightZero (fun x => tan x/x) 1 := by
  simpa using (quotientPoint tan_zero (show id (0:ℝ) = 0 from rfl)
    (Real.hasDerivAt_tan (by simp : cos 0 ≠ 0)) (hasDerivAt_id 0) one_ne_zero).mono_left rightDeleted
theorem exercise_6_3_6_c : RightZero (fun x => log (cos x)/x) 0 := by
  simpa using (quotientPoint (by simp) (show id (0:ℝ) = 0 from rfl)
    ((Real.hasDerivAt_cos 0).log (by simp)) (hasDerivAt_id 0) one_ne_zero).mono_left rightDeleted

theorem exercise_6_3_6_d : RightZero (fun x => (tan x-x)/x^3) (1/3) := by
  have C := Real.hasDerivAt_tan (by simp : cos 0 ≠ 0)
  refine theorem_6_3_3_a (.inr (.inr (.inl ⟨0,rfl⟩))) (D := fun x => tan x ^ 2)
    (E := fun x => 3*x^2) ?_ (by
      simpa [Pi.sub_def] using (C.sub (hasDerivAt_id' 0)).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) (by simpa using (hasDerivAt_pow 3 (0:ℝ)).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) ?_
  · filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos)] with x hx
    have h := (cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2⟩).ne'
    refine ⟨?_,by simpa using hasDerivAt_pow 3 x,mul_ne_zero (by norm_num) (pow_ne_zero _ hx.1.ne')⟩
    convert (Real.hasDerivAt_tan h).sub (hasDerivAt_id' x) using 1 <;> try rfl
    rw [tan_eq_sin_div_cos]; field_simp; nlinarith [sin_sq_add_cos_sq x]
  have T := (exercise_6_3_6_b.pow 2).div_const 3
  rw [one_pow] at T
  apply T.congr'
  filter_upwards [eventually_mem_nhdsWithin] with x (h : 0 < x)
  rw [div_pow]; field_simp

theorem exercise_6_3_7_a : AtZero (fun x => arctan x/x) 1 := by
  simpa using quotientPoint arctan_zero (show id (0:ℝ) = 0 from rfl)
    (Real.hasDerivAt_arctan 0) (hasDerivAt_id 0) one_ne_zero
theorem exercise_6_3_7_b : Tendsto (fun x => 1/(x*(log x)^2)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  apply tendsto_inv_nhdsGT_zero.comp (f := fun x => x*log x^2)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have u := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at u
    apply u.congr'
    filter_upwards [self_mem_nhdsWithin] with x (p : 0 < x)
    rw [mul_pow,← sqrt_eq_rpow,sq_sqrt p.le,mul_comm]
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact mul_pos hx.1 (sq_pos_of_ne_zero (log_neg hx.1 hx.2).ne)
theorem exercise_6_3_7_c : RightZero (fun x => x^3*log x) 0 := by
  simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < ((3:ℕ):ℝ))
theorem exercise_6_3_7_d : Tail (fun x => x^3/exp x) 0 := by
  simpa [exp_neg,div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
theorem exercise_6_3_8_a : Tail (fun x => log x/x^2) 0 := by
  simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < ((2:ℕ):ℝ))).tendsto_div_nhds_zero
theorem exercise_6_3_8_b : Tail (fun x => log x/√x) 0 := by
  simpa [sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
theorem exercise_6_3_8_c : RightZero (fun x => x*log (sin x)) 0 := by
  have T := example_6_3_7_b.mul example_6_3_6_c
  rw [zero_mul] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x h
  have q := (log_neg h.1 h.2).ne
  field_simp
theorem exercise_6_3_8_d : Tail (fun x => (x+log x)/(x*log x)) 0 := by
  have T := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).add
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [add_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop 1] with x h
  have z := (log_pos h).ne'
  have p := zero_lt_one.trans h
  simp only [Function.comp_apply]; field_simp

theorem exercise_6_3_9_a : RightZero (fun x => x^(2*x)) 1 := by
  rw [← exp_zero]
  exact positivePower self_mem_nhdsWithin (by simpa [mul_assoc] using example_6_3_7_b.const_mul 2)
theorem exercise_6_3_9_b : RightZero (fun x => (1+3/x)^x) 1 := largeBase (by norm_num)
theorem exercise_6_3_9_c : Tail (fun x => (1+3/x)^x) (exp 3) := eulerPower (by norm_num)
theorem exercise_6_3_9_d : RightZero (fun x => 1/x-1/arctan x) 0 := by
  refine reciprocalDifference (eventually_mem_nhdsWithin.mono fun x h => (arctan_pos.mpr h).ne')
    Real.hasDerivAt_arctan arctan_zero (by simp) ?_
  simpa [Pi.div_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).div ((p170_l55 0).const_add 1) (by norm_num)
theorem exercise_6_3_10_a : Tail (fun x => x^(1/x)) 1 := tendsto_rpow_div
theorem exercise_6_3_10_b : RightZero (fun x => (sin x)^x) 1 := by
  rw [← exp_zero]; exact positivePower rightSin exercise_6_3_8_c
theorem exercise_6_3_10_c : RightZero (fun x => x^(sin x)) 1 := by
  rw [← exp_zero]
  apply positivePower self_mem_nhdsWithin
  have T := (sineRatio.mono_left rightDeleted).mul example_6_3_7_b
  rw [one_mul] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with x (h : 0 < x)
  field_simp

theorem nearQuarter : ∀ᶠ x in 𝓝[<] (π/2), 0 < sin x ∧ 0 < cos x := by
  filter_upwards [Ioo_mem_nhdsLT (half_pos pi_pos)] with x h
  exact ⟨sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],h.2⟩⟩

theorem exercise_6_3_10_d : Tendsto (fun x => 1/cos x-tan x) (𝓝[<] (π/2)) (𝓝 0) := by
  have T := (continuous_cos.tendsto (π/2)).div ((continuous_sin.tendsto _).const_add 1) (by simp)
  simp only [cos_pi_div_two,zero_div] at T
  apply (T.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nearQuarter] with x h
  have A := h.1
  have B := h.2
  simp only [Pi.div_apply]; rw [tan_eq_sin_div_cos]; field_simp; nlinarith [sin_sq_add_cos_sq x]

theorem exercise_6_3_11 (H : ∀ x > 0, HasDerivAt f (g x) x)
    (T : Tail (fun x => f x+g x) A) : Tail f A ∧ Tail g 0 := by
  have U : Tail (fun x => (exp x*f x)/exp x) A := by
    refine theorem_6_3_5_a (.inl rfl) (D := fun x => exp x*f x+exp x*g x) (E := exp)
      ?_ (.inl Real.tendsto_exp_atTop) (T.congr' (Eventually.of_forall fun x => ?_))
    · exact (eventually_gt_atTop 0).mono fun x h =>
        ⟨(Real.hasDerivAt_exp x).mul (H x h),Real.hasDerivAt_exp x,(exp_pos _).ne'⟩
    dsimp only; rw [← mul_add,mul_div_cancel_left₀ _ (exp_pos _).ne']
  have V : Tail f A := U.congr' (Eventually.of_forall fun x => mul_div_cancel_left₀ _ (exp_pos x).ne')
  exact ⟨V,by simpa using T.sub V⟩

theorem exercise_6_3_12 :
    (∀ᶠ x in 𝓝[<] (π/2), deriv tan x / deriv (fun t => 1/cos t) x = (1/cos x)/tan x) ∧
    Tendsto (fun x => tan x/(1/cos x)) (𝓝[<] (π/2)) (𝓝 1) := by
  constructor
  · filter_upwards [nearQuarter] with x h
    obtain ⟨u,v⟩ := (example_6_1_7_d x).2.2 h.2.ne'
    have z := h.2
    rw [u.deriv,v.deriv,tan_eq_sin_div_cos]; have p := h.1; field_simp
  have T := continuous_sin.tendsto (π/2)
  rw [sin_pi_div_two] at T
  apply (T.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nearQuarter] with x h
  have z := h.2
  rw [tan_eq_sin_div_cos]; field_simp

abbrev RatioCancellation := @exercise_6_3_1
abbrev RatioSign := @exercise_6_3_2
abbrev SmoothRatioFailure := @exercise_6_3_3
abbrev RationalSquareObstruction := @hint_6_3_4
abbrev RationalSquareSine := @exercise_6_3_4
abbrev RippleOverSine := @exercise_6_3_5
abbrev IncrementOverSine := @exercise_6_3_6_a
abbrev TangentFirstOrder := @exercise_6_3_6_b
abbrev LogCosineSlope := @exercise_6_3_6_c
abbrev CubicTangentError := @exercise_6_3_6_d
abbrev ArctangentFirstOrder := @exercise_6_3_7_a
abbrev InverseSquaredLogProduct := @exercise_6_3_7_b
abbrev CubicLogLimit := @exercise_6_3_7_c
abbrev CubicOverExp := @exercise_6_3_7_d
abbrev LogOverSquare := @exercise_6_3_8_a
abbrev LogOverRoot := @exercise_6_3_8_b
abbrev SineLogProduct := @exercise_6_3_8_c
abbrev TwoReciprocals := @exercise_6_3_8_d
abbrev TwiceSelfPower := @exercise_6_3_9_a
abbrev ThreeOverSmall := @exercise_6_3_9_b
abbrev ThreeOverLarge := @exercise_6_3_9_c
abbrev ReciprocalArctangent := @exercise_6_3_9_d
abbrev VariableRoot := @exercise_6_3_10_a
abbrev SineBase := @exercise_6_3_10_b
abbrev SineExponent := @exercise_6_3_10_c
abbrev SecantMinusTangent := @exercise_6_3_10_d
abbrev ExponentialMultiplier := @exercise_6_3_11
abbrev CircularHospital := @exercise_6_3_12

end
end Bartle.RealAnalysis.Chapter06
