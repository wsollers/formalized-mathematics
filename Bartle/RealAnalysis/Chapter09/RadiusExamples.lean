import Bartle.RealAnalysis.Chapter09.PowerCalculus
import Bartle.RealAnalysis.Chapter09.Multipliers

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
set_option maxRecDepth 2048
open Chapter03 Filter Topology Real FormalMultilinearSeries
open scoped ENNReal NNReal
variable {a : SeqR} {x p q : ℝ}

theorem convergenceIff : converges a x ↔ ordered (fun n => power a n x) := by
  let u := fun n => power a n x
  have e (n) : ∑ i ∈ Finset.range (n+1), u i = ps u n + u 0 := Finset.sum_range_succ' _ _
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,((h.comp (tendsto_add_atTop_nat 1)).sub_const (u 0)).congr'
      (.of_forall fun n => by change (∑ i ∈ Finset.range (n+1), u i) - _ = _; rw [e,add_sub_cancel_right])⟩
  · rintro ⟨s,h⟩
    exact ⟨s+u 0,(tendsto_add_atTop_iff_nat 1).mp
      ((h.add_const _).congr' (.of_forall fun i => (e i).symm))⟩

-- 280:48-281:3 FactorialPowerDomain
theorem p280_l48 : rad (fun n => n.factorial) = 0 ∧
    ∀ x, converges (fun n => n.factorial) x ↔ x = 0 := by
  have t : Lim (fun n : ℕ => |(n.factorial:ℝ)/(n+1).factorial|) 0 := by
    apply tendsto_one_div_add_atTop_nhds_zero_nat.congr'
    filter_upwards with i
    rw [abs_of_nonneg (by positivity),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  have l := p282_l03 (.of_forall fun _ => by positivity) t
  rw [ENNReal.ofReal_zero] at l
  exact ⟨l,(exercise_9_4_4 _).1 l⟩

-- 284:67-68 VacuousEvenness
theorem exercise_9_4_10_counterexample :
    ∃ a : SeqR, rad a = 0 ∧ (∀ x ∈ inside a, seriesLimit (fun n => power a n x) (valueAt a x) ∧
      valueAt a x = valueAt a (-x)) ∧ Odd (1:ℕ) ∧ a 1 ≠ 0 := by
  refine ⟨fun n => n.factorial,p280_l48.1,?_,by decide,by norm_num⟩
  intro x hx
  simp [inside,p281_l21,p280_l48.1] at hx

-- 280:52-281:3 GeometricPowerDomain
theorem p280_l52 : rad (fun _ => 1) = 1 ∧ ∀ x, converges (fun _ => 1) x ↔ |x| < 1 := by
  have r : rad (fun _ => 1) = 1 := by
    simpa using p282_l03 (a := fun _ => 1) (.of_forall fun _ => one_ne_zero)
      (L := 1) (by simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))
  refine ⟨r,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact lt_of_not_ge fun l => (example_3_7_6_a l).1 (by simpa [power] using zeroTermTest h)
  · exact ⟨_,(by simpa [power] using (hasSum_geometric_of_abs_lt_one h).tendsto_sum_nat :
        seriesLimit (fun n => power (fun _ => 1) n x) (1-x)⁻¹)⟩

-- 280:52-281:3 ReciprocalFactorialDomain
theorem p280_l53 : rad (fun n => 1/(n.factorial:ℝ)) = ∞ ∧
    ∀ x, converges (fun n => 1/(n.factorial:ℝ)) x := by
  have s (x) : Summable (fun n => power (fun i => 1/(i.factorial:ℝ)) n x) := by
    simpa [power,div_eq_mul_inv,mul_comm] using summable_pow_div_factorial x
  exact ⟨top_unique (ENNReal.le_of_forall_nnreal_lt fun r _ => by simpa using radiusOfSummable (s r)),
    fun x => ⟨_,(s x).hasSum.tendsto_sum_nat⟩⟩

-- 281:41-52 NoGeometricEndpoints
theorem p281_l41 : ¬ converges (fun _ => 1) (-1) ∧ ¬ converges (fun _ => 1) 1 := by
  simp [p280_l52.2]
def harmCoeff (n : ℕ) : ℝ := 1/n
def sqCoeff (n : ℕ) : ℝ := 1/(n:ℝ)^2
def reflected (n : ℕ) := (-1:ℝ)^n*harmCoeff n

theorem harmonicRadius : rad harmCoeff = 1 := by
  have h : Lim (fun n => |harmCoeff n/harmCoeff (n+1)|) 1 := by
    have t := example_3_1_6_a.const_add 1
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [harmCoeff,Nat.cast_add,Nat.cast_one]
    rw [abs_of_nonneg (by positivity)]
    field_simp <;> ring
  simpa using p282_l03 ((eventually_ge_atTop 1).mono fun n hn => by unfold harmCoeff; positivity) h
-- 281:45-54 OnlyNegativeEndpoint
theorem p281_l45 : rad harmCoeff = 1 ∧ converges harmCoeff (-1) ∧ ¬ converges harmCoeff 1 := by
  refine ⟨harmonicRadius,convergenceIff.mpr ?_,mt convergenceIff.mp ?_⟩
  · convert scaleSeries (-1) p265_l29.1 using 1; ext; simp [power,harmCoeff,pow_succ]; ring
  · simpa [power,harmCoeff] using example_3_7_6_b.2
-- 281:45-54 BothSquareEndpoints
theorem p281_l46 : rad sqCoeff = 1 ∧ ∀ x : ℝ, |x| = 1 → Summable (fun n => power sqCoeff n x) := by
  have t : timesIndex sqCoeff = harmCoeff := by
    ext n; by_cases l : n=0
    · simp [l,timesIndex,sqCoeff,harmCoeff]
    · unfold timesIndex sqCoeff harmCoeff; field_simp
  constructor
  · rw [← harmonicRadius,← t]; unfold rad definition_9_4_8; rw [exercise_9_4_8]
  · intro x h
    apply summable_abs_iff.mp
    simpa [power,sqCoeff,abs_mul,abs_pow,h,abs_div] using
      (orderedNonneg (fun n _ => by positivity)).mp example_3_7_6_c
-- 281:54-56 OnlyPositiveEndpoint
theorem p281_l54 : rad reflected = 1 ∧ converges reflected 1 ∧ ¬ converges reflected (-1) := by
  have e : root reflected = root harmCoeff := by ext i; simp [root,reflected,abs_mul,abs_pow]
  have w (x) : converges reflected x ↔ converges harmCoeff (-x) := by
    have e : (fun n => power reflected n x) = fun n => power harmCoeff n (-x) := by
      funext n; unfold power reflected; rw [neg_eq_neg_one_mul x,mul_pow]; ring
    unfold converges; rw [e]
  rw [w,w,neg_neg]
  refine ⟨?_,p281_l45.2⟩
  unfold rad definition_9_4_8 growth p281_l13; rw [e]; exact harmonicRadius
-- 283:3-7 DerivativeEndpointChange
theorem p283_l03 : converges (diffCoeff sqCoeff) (-1) ∧ ¬ converges (diffCoeff sqCoeff) 1 := by
  have e (x : ℝ) (n : ℕ) : power (diffCoeff sqCoeff) n x = x^n/(n+1) := by
    unfold power diffCoeff timesIndex sqCoeff; push_cast; field_simp
  constructor
  · apply convergenceIff.mpr
    convert scaleSeries (-1) exercise_9_3_1_b.1 using 1; ext; rw [e,pow_succ]; ring
  · intro h
    have g := (orderedNonneg (x := fun n => power (diffCoeff sqCoeff) n 1)
      (fun n _ => by rw [e]; positivity)).mp (convergenceIff.mp h)
    apply not_summable_one_div_natCast; apply (summable_nat_add_iff 1).mp
    simpa [e] using g

theorem limitRadiusOne (u : Lim (root a) 1) : rad a = 1 := by
  have t := ENNReal.continuous_ofReal.continuousAt.tendsto.comp u
  simpa [rad,definition_9_4_8,growth,p281_l13,Function.comp_def] using congrArg Inv.inv t.limsup_eq

-- 284:54-54 InverseSelfPowerRadius
theorem exercise_9_4_6_a : rad (fun n => 1/(n:ℝ)^n) = ∞ := by
  apply (p281_l15 _).2.2.mp
  have t : Lim (root (fun n => 1/(n:ℝ)^n)) 0 := by
    apply example_3_1_6_a.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [root,abs_of_pos (by positivity),one_div,one_div,inv_rpow (by positivity),
      pow_rpow_inv_natCast (by positivity) (by omega)]
  simpa [growth,p281_l13,Function.comp_def] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp t).limsup_eq
-- 284:54-54 PolynomialFactorialRadius
theorem exercise_9_4_6_b (α : ℝ) : rad (fun n => (n:ℝ)^α/n.factorial) = ∞ := by
  rw [p281_l24]
  apply ofScalars_radius_eq_top_of_tendsto
  · filter_upwards [eventually_ge_atTop 1] with n hn; positivity
  have t := (example_3_1_6_a.const_add 1).rpow_const (p := α) (Or.inl (by norm_num))
  have v := t.mul tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity),
    Nat.factorial_succ,show (1:ℝ)+1/n = (n+1)/n by field_simp <;> ring,div_rpow (by positivity) (by positivity)]
  push_cast; field_simp
-- 284:55-55 SelfPowerFactorialRadius
theorem exercise_9_4_6_c : rad (fun n => (n:ℝ)^n/n.factorial) = ENNReal.ofReal (1/exp 1) := by
  apply p282_l03 ((eventually_ge_atTop 1).mono fun i hi => by positivity)
  apply ((tendsto_const_nhds (x := (1:ℝ))).div example_3_3_6.2.2.1 (exp_pos 1).ne').congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Pi.div_apply]
  rw [← reverseEuler n hn,reversePower,abs_of_pos (by positivity),Nat.factorial_succ,pow_succ]
  push_cast; field_simp
-- 284:55-55 ReciprocalLogRadius
theorem exercise_9_4_6_d : rad (fun n => (log n)⁻¹) = 1 := by
  have t := (example_3_1_6_a.const_add 1).log (by norm_num)
  have v := (t.mul logTop.inv_tendsto_atTop).const_add 1
  simp only [mul_zero,add_zero] at v
  rw [← ENNReal.ofReal_one]
  have p (i : ℕ) (hi : 2 ≤ i) : 0 < log i := log_pos
    (show (1:ℝ) < i by exact_mod_cast (show 1 < i by omega))
  apply p282_l03 ((eventually_ge_atTop 2).mono fun n hn => inv_ne_zero (p n hn).ne')
  apply v.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have l := p n hn
  have b := p (n+1) (by omega)
  simp only [Pi.inv_apply]
  rw [abs_of_pos (by positivity),show (1:ℝ)+1/n = (↑(n+1:ℕ):ℝ)/n by push_cast; field_simp <;> ring,
    log_div (by positivity) (by positivity)]
  field_simp <;> ring
-- 284:56-56 InverseCentralBinomialRadius
theorem exercise_9_4_6_e : rad (fun n => (n.factorial:ℝ)^2/(2*n).factorial) = 4 := by
  have t := (tendsto_const_nhds (x := (4:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  rw [mul_zero,sub_zero] at t
  suffices rad (fun n => (n.factorial:ℝ)^2/(2*n).factorial) = ENNReal.ofReal 4 by simpa
  apply p282_l03 (.of_forall fun n => by positivity)
  apply t.congr'
  filter_upwards with n
  rw [abs_of_pos (by positivity),show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ (2*n+1),
    Nat.factorial_succ (2*n),Nat.factorial_succ n]
  push_cast; field_simp <;> ring
-- 284:56-56 NegativeSquareRootExponentRadius
theorem exercise_9_4_6_f : rad (fun n => (n:ℝ)^(-√(n:ℝ))) = 1 := by
  apply limitRadiusOne
  have h := ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp natTop).neg.exp
  simp only [neg_zero,NormedSpace.exp_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have u : 0 < (n:ℝ) := by positivity
  change NormedSpace.exp (-(log (n:ℝ)^1/(n:ℝ)^(1/2:ℝ))) = root _ n
  rw [← Real.exp_eq_exp_ℝ,rpow_one,← sqrt_eq_rpow,root,abs_of_pos (rpow_pos_of_pos u _),← rpow_mul u.le,rpow_def_of_pos u]
  congr 1
  field_simp [u.ne', (sqrt_pos.mpr u).ne'] <;> nlinarith [congrArg (fun z : ℝ => z*log n) (sq_sqrt u.le)]

theorem boundedRadius (h : ∀ n ≥ 1, |a n| ≤ q) : 1 ≤ rad a := by
  rw [p281_l24,← ENNReal.coe_one]
  apply FormalMultilinearSeries.le_radius_of_eventually_le _ q
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa [ofScalars_norm,Real.norm_eq_abs] using h n hn
theorem sparseRadius (h : ∀ n ≥ 1, |a n| ≤ q) (hp : 0 < p)
    (w : ∃ᶠ n in atTop, p ≤ |a n|) : rad a = 1 := by
  apply le_antisymm _ (boundedRadius h)
  by_contra! e
  have t := ((theorem_9_4_9 a 1).1 (by change ↑‖(1:ℝ)‖₊ < rad a; simpa using e)).tendsto_atTop_zero.abs
  simp only [power,one_pow,mul_one,abs_zero] at t
  exact w ((t.eventually (gt_mem_nhds hp)).mono fun _ l => l.not_ge)

def indicatorCoeff (g : ℕ → ℕ) (n : ℕ) : ℝ := by
  classical
  exact if ∃ k ≥ 1, g k = n then 1 else 0
theorem indicatorRadius (g : ℕ → ℕ) (w : ∀ n, n ≤ g n) : rad (indicatorCoeff g) = 1 := by
  classical
  apply sparseRadius (q := 1) (fun i _ => by unfold indicatorCoeff; split <;> norm_num) one_pos
  rw [frequently_atTop]
  intro N
  exact ⟨g (N+1),by have := w (N+1); omega,by
    simp [indicatorCoeff,show ∃ i ≥ 1, g i = g (N+1) from ⟨_,by omega,rfl⟩]⟩
-- 284:57-61 SquareIndicatorRadius
theorem exercise_9_4_7_a : rad (indicatorCoeff (fun n => n^2)) = 1 :=
  indicatorRadius _ (fun i => by cases i <;> simp <;> nlinarith)
-- 284:61-62 FactorialIndicatorRadius
theorem exercise_9_4_7_b : rad (indicatorCoeff Nat.factorial) = 1 :=
  indicatorRadius _ Nat.self_le_factorial
-- 284:65-65 TrappedCoefficientRadius
theorem exercise_9_4_9 (hp : 0 < p) (h : ∀ n ≥ 1, p ≤ |a n| ∧ |a n| ≤ q) : rad a = 1 :=
  sparseRadius (fun i hi => (h i hi).2) hp ((eventually_ge_atTop 1).mono fun i hi => (h i hi).1).frequently

-- 284:48-50 RadiusRatioAndNonexistence
theorem exercise_9_4_5 :
    (∀ b : SeqR, (∀ᶠ n in atTop, b n ≠ 0) → ∀ L, Lim (fun n => |b n/b (n+1)|) L →
      rad b = ENNReal.ofReal L) ∧
    ∃ b : SeqR, NZ b ∧ rad b = 1 ∧ ¬ ∃ L, Lim (fun n => |b n/b (n+1)|) L := by
  let b (n : ℕ) : ℝ := if n%2=0 then 1 else 2
  refine ⟨fun _ h _ => p282_l03 h,b,fun n _ => by unfold b; split <;> norm_num,
    exercise_9_4_9 (q := 2) one_pos (fun i _ => by unfold b; split <;> norm_num),?_⟩
  rintro ⟨L,t⟩
  have u : Lim (fun _ => (1:ℝ)/2) L := by
    apply (t.comp (show StrictMono (fun n : ℕ => 2*n) by intro i j h; change 2*i < 2*j; omega).tendsto_atTop).congr'
    filter_upwards with n; simp [b,show (2*n+1)%2≠0 by omega]
  have v : Lim (fun _ => (2:ℝ)) L := by
    apply (t.comp (show StrictMono (fun n : ℕ => 2*n+1) by intro i j h; change 2*i+1 < 2*j+1; omega).tendsto_atTop).congr'
    filter_upwards with n; simp [b,show (2*n+1)%2≠0 by omega,show (2*n+1+1)%2=0 by omega]
  linarith [tendsto_nhds_unique u tendsto_const_nhds,tendsto_nhds_unique v tendsto_const_nhds]

abbrev FactorialPowerDomain := @p280_l48
abbrev VacuousEvenness := @exercise_9_4_10_counterexample
abbrev GeometricPowerDomain := @p280_l52
abbrev ReciprocalFactorialDomain := @p280_l53
abbrev NoGeometricEndpoints := @p281_l41
abbrev OnlyNegativeEndpoint := @p281_l45
abbrev BothSquareEndpoints := @p281_l46
abbrev OnlyPositiveEndpoint := @p281_l54
abbrev DerivativeEndpointChange := @p283_l03
abbrev InverseSelfPowerRadius := @exercise_9_4_6_a
abbrev PolynomialFactorialRadius := @exercise_9_4_6_b
abbrev SelfPowerFactorialRadius := @exercise_9_4_6_c
abbrev ReciprocalLogRadius := @exercise_9_4_6_d
abbrev InverseCentralBinomialRadius := @exercise_9_4_6_e
abbrev NegativeSquareRootExponentRadius := @exercise_9_4_6_f
abbrev SquareIndicatorRadius := @exercise_9_4_7_a
abbrev FactorialIndicatorRadius := @exercise_9_4_7_b
abbrev TrappedCoefficientRadius := @exercise_9_4_9
abbrev RadiusRatioAndNonexistence := @exercise_9_4_5

end
end Bartle.RealAnalysis.Chapter09
