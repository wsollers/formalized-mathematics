import Bartle.RealAnalysis.Chapter09.Radius
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
set_option maxRecDepth 2048
open Chapter03 Chapter07 Chapter08 Filter Topology Set
open scoped ENNReal NNReal
variable {a b : SeqR} {x y z r : ℝ} {K : Set ℝ}

theorem smallNorm {x y : ℝ} (l : |x| ≤ |y|) : (↑‖x‖₊ : ℝ≥0∞) ≤ ↑‖y‖₊ :=
  ENNReal.coe_le_coe.mpr (by change ‖x‖ ≤ ‖y‖; simpa [Real.norm_eq_abs] using l)
theorem inner (h : x ∈ inside a) : ∃ r : ℝ, |x| < r ∧ r ∈ inside a := by
  obtain ⟨s,p,q⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  refine ⟨s,?_,?_⟩
  · have l : ‖x‖ < (s:ℝ) := ENNReal.coe_lt_coe.mp p
    simpa [Real.norm_eq_abs] using l
  · change ↑‖(s:ℝ)‖₊ < rad a; simpa using q
theorem neighborhood (h : x ∈ inside a) : inside a ∈ 𝓝 x := by
  obtain ⟨s,p,q⟩ := inner h
  exact (continuous_abs.continuousAt.eventually (gt_mem_nhds p)).mono fun y hy =>
    lt_of_le_of_lt (smallNorm (hy.le.trans (le_abs_self _))) q
theorem compactBound (c : IsCompact K) (j : K ⊆ inside a) (e : K.Nonempty) :
    ∃ y ∈ inside a, ∀ x ∈ K, |x| ≤ |y| := by
  obtain ⟨y,h,p⟩ := c.exists_isMaxOn e continuous_abs.continuousOn
  exact ⟨_,j h,fun _ hx => p hx⟩

-- 281:28-35 CompactGeometricPowerBound
theorem p281_l28 (c : IsCompact K) (j : K ⊆ inside a) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop, ∀ x ∈ K, |power a n x| ≤ q^n := by
  by_cases e : K.Nonempty
  · obtain ⟨y,v,m⟩ := compactBound c j e
    obtain ⟨s,p,l⟩ := inner v
    have u := (abs_nonneg _).trans_lt p
    obtain ⟨q,b,d⟩ := exists_between ((div_lt_one u).mpr p)
    have t := (radSum l).tendsto_atTop_zero
    refine ⟨q,⟨lt_of_le_of_lt (by positivity) b,d⟩,?_⟩
    filter_upwards [t.eventually (gt_mem_nhds one_pos)] with n hn x hx
    have w := (m x hx).trans ((div_lt_iff₀ u).mp b).le
    rw [abs_of_pos u] at hn
    rw [power,abs_mul,abs_pow]
    calc
      _ ≤ |a n| * (q*s)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) w _) (abs_nonneg _)
      _ = (|a n| * s^n)*q^n := by rw [mul_pow]; ring
      _ ≤ q^n := mul_le_of_le_one_left
        (pow_nonneg (lt_of_le_of_lt (by positivity) b).le _) hn.le
  · exact ⟨1/2,by constructor <;> norm_num,.of_forall fun _ x hx => (e ⟨x,hx⟩).elim⟩

-- 282:26-30 CompactGeometricMargin
theorem p282_l26 (c : IsCompact K) (j : K ⊆ inside a) (h : rad a = ENNReal.ofReal r)
    (p : 0 < r) : ∃ q ∈ Ioo (0:ℝ) 1, ∀ x ∈ K, |x| < q*r := by
  by_cases e : K.Nonempty
  · obtain ⟨y,v,m⟩ := compactBound c j e
    have l : |y| < r := by
      change ↑‖y‖₊ < rad a at v
      rw [h,← ENNReal.ofReal_coe_nnreal,coe_nnnorm,Real.norm_eq_abs,ENNReal.ofReal_lt_ofReal_iff p] at v
      exact v
    obtain ⟨z,b,d⟩ := exists_between l
    exact ⟨z/r,⟨div_pos ((abs_nonneg _).trans_lt b) p,(div_lt_one p).mpr d⟩,
      fun x hx => by rw [div_mul_cancel₀ _ p.ne']; exact (m x hx).trans_lt b⟩
  · exact ⟨1/2,by constructor <;> norm_num,fun x hx => (e ⟨x,hx⟩).elim⟩

-- 282:18-30 CompactPowerConvergence
theorem theorem_9_4_10 (c : IsCompact K) (j : K ⊆ inside a) :
    USum (zeroFamily (power a)) (valueAt a) K := by
  by_cases e : K.Nonempty
  · obtain ⟨y,v,m⟩ := compactBound c j e
    apply uniformZero (radSum v)
    intro n x hx
    rw [Real.norm_eq_abs,power,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (m _ hx) _) (abs_nonneg _)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    exact fun _ _ => .of_forall fun _ x hx => (e ⟨x,hx⟩).elim

-- 282:31-38 PowerContinuityAndIntegral
theorem theorem_9_4_11 (a : SeqR) : ContinuousOn (valueAt a) (inside a) ∧
    ∀ y z, y < z → Icc y z ⊆ inside a → R (valueAt a) y z ∧
      seriesLimit (fun n => J (power a n) y z) (J (valueAt a) y z) := by
  have u (n : ℕ) : Continuous (zeroFamily (power a) n) := by unfold zeroFamily power; fun_prop
  constructor
  · intro x hx
    obtain ⟨r,p,q⟩ := inner hx
    have j : Icc (-r) r ⊆ inside a := fun t ht =>
      lt_of_le_of_lt (smallNorm ((abs_le.mpr ht).trans (le_abs_self r))) q
    exact ((theorem_9_4_2 (fun n _ => (u n).continuousOn) (theorem_9_4_10 isCompact_Icc j)).continuousAt
      (Icc_mem_nhds (abs_lt.mp p).1 (abs_lt.mp p).2)).continuousWithinAt
  · intro y z l j
    obtain ⟨t,h⟩ := theorem_9_4_3 l (fun n _ => theorem_7_2_6 l (u n).continuousOn)
      (theorem_9_4_10 isCompact_Icc j)
    exact ⟨t,h⟩

def timesIndex (a : SeqR) : SeqR := fun n => n*a n
def diffCoeff (a : SeqR) : SeqR := fun n => timesIndex a (n+1)

-- 284:63-63 RootGrowthIndexFactor
theorem exercise_9_4_8 (a : SeqR) : growth (timesIndex a) = growth a := by
  let u (n) := ENNReal.ofReal (root a n)
  let v (n : ℕ) := ENNReal.ofReal ((n:ℝ)^(1/(n:ℝ)))
  have t : Tendsto v atTop (𝓝 1) := by
    simpa [Function.comp_def,v] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp example_3_1_11_d
  have e : growth (timesIndex a) = limsup (u*v) atTop := by
    apply limsup_congr
    filter_upwards with n
    change ENNReal.ofReal (|(n:ℝ)*a n| ^ (1/(n:ℝ))) = _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n),Real.mul_rpow (Nat.cast_nonneg n) (abs_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),mul_comm]
    rfl
  rw [e]; change _ = limsup u atTop
  exact le_antisymm (by simpa [t.limsup_eq] using (ENNReal.limsup_mul_le'
    (u := u) (v := v) (f := atTop) (.inr (by simp [t.limsup_eq])) (.inr (by simp [t.limsup_eq]))))
    (by simpa [t.liminf_eq] using ENNReal.le_limsup_mul (u := u) (v := v) (f := atTop))

-- 282:52-55 BoundedRootsAfterWeighting
theorem p282_l52 (a : SeqR) : definition_3_2_1 (root (timesIndex a)) ↔ definition_3_2_1 (root a) := by
  rw [boundedRoot,boundedRoot,exercise_9_4_8]
theorem radiusOfSummable (h : Summable (fun n => power a n x)) : ↑‖x‖₊ ≤ rad a :=
  radiusBound ⟨_,h.hasSum.tendsto_sum_nat⟩
theorem compareRadius (h : ∀ x : ℝ, 0 < x → x ∈ inside a → Summable (fun n => power b n x)) :
    rad a ≤ rad b := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  by_cases z : r = 0
  · simp [z]
  simpa using radiusOfSummable (h r (by exact_mod_cast pos_of_ne_zero z)
    (by change ↑‖(r:ℝ)‖₊ < rad a; simpa using hr))

theorem shiftRadius (a : SeqR) : rad (fun n => a (n+1)) = rad a := by
  have e (x : ℝ) (p : 0 < x) : Summable (fun n => power a n x) ↔
      Summable (fun n => power (fun i => a (i+1)) n x) := by
    rw [← summable_nat_add_iff 1]
    constructor
    · intro h; convert h.mul_right x⁻¹ using 1 <;> try rfl
      ext i; unfold power; rw [pow_succ]; field_simp
    · intro h; convert h.mul_right x using 1 <;> try rfl
      ext i; unfold power; rw [pow_succ]; ring
  exact le_antisymm (compareRadius fun x p l => (e x p).mpr ((theorem_9_4_9 _ _).1 l))
    (compareRadius fun x p l => (e x p).mp ((theorem_9_4_9 _ _).1 l))

-- 282:44-60 PowerSeriesDerivative
theorem theorem_9_4_12 (a : SeqR) : rad (diffCoeff a) = rad a ∧
    ∀ x ∈ inside a, HasDerivAt (valueAt a) (valueAt (diffCoeff a) x) x := by
  have r : rad (diffCoeff a) = rad a := (shiftRadius (timesIndex a)).trans
    (by rw [rad,definition_9_4_8,exercise_9_4_8]; rfl)
  refine ⟨r,fun x hx => ?_⟩
  obtain ⟨s,w,k⟩ := inner hx
  have j : s ∈ inside (diffCoeff a) := by change ↑‖s‖₊ < rad _; rw [r]; exact k
  have m (y) (hy : y ∈ Ioo (-s) s) : y ∈ inside a :=
    lt_of_le_of_lt (smallNorm ((abs_lt.mpr hy).le.trans (le_abs_self _))) k
  have d (n : ℕ) (y : ℝ) (_ : y ∈ Ioo (-s) s) :
      HasDerivAt (power a (n+1)) (power (diffCoeff a) n y) y := by
    convert (hasDerivAt_pow (n+1) y).const_mul (a (n+1)) using 1 <;> try rfl
    simp [diffCoeff,timesIndex,power]; ring
  have t := hasDerivAt_tsum_of_isPreconnected (g := fun n => power a (n+1))
    (g' := power (diffCoeff a)) (radSum j) isOpen_Ioo isPreconnected_Ioo d
    (fun n y hy => by
      rw [Real.norm_eq_abs,power,abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_lt.mpr hy).le.trans (le_abs_self _)) _) (abs_nonneg _))
    (abs_lt.mp w) ((summable_nat_add_iff 1).mpr ((theorem_9_4_9 _ _).1 hx)) (abs_lt.mp w)
  apply (t.const_add (a 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp w).1 (abs_lt.mp w).2] with y hy
  simpa [valueAt,power] using ((theorem_9_4_9 _ _).1 (m y hy)).tsum_eq_zero_add

def higher (a : SeqR) (k : ℕ) : SeqR :=
  fun n => ((n+k).factorial:ℝ)/n.factorial * a (n+k)
theorem highStep (a : SeqR) (k) : higher a (k+1) = diffCoeff (higher a k) := by
  ext n; unfold higher diffCoeff timesIndex; dsimp only
  rw [show n+1+k=n+(k+1) by omega,Nat.factorial_succ n,Nat.cast_mul]
  field_simp

-- 283:9-22 IteratedPowerDerivatives
theorem p283_l09 (a : SeqR) (k) : rad (higher a k) = rad a ∧
    (∀ x ∈ inside a, HasSum (fun n => power (higher a k) n x) (iteratedDeriv k (valueAt a) x)) ∧
    ∀ K, IsCompact K → K ⊆ inside a →
      USum (zeroFamily (power (higher a k))) (iteratedDeriv k (valueAt a)) K := by
  have step (n) : rad (higher a n) = rad a ∧ ∀ x ∈ inside a,
      iteratedDeriv n (valueAt a) x = valueAt (higher a n) x := by
    induction n with
    | zero =>
      have e : higher a 0 = a := by ext i; simp [higher,Nat.factorial_ne_zero]
      simp [e]
    | succ n ih =>
      rw [highStep]
      refine ⟨(theorem_9_4_12 _).1.trans ih.1,fun x hx => ?_⟩
      rw [iteratedDeriv_succ]
      apply HasDerivAt.deriv
      apply ((theorem_9_4_12 _).2 x (by change ↑‖x‖₊ < rad _; rw [ih.1]; exact hx)).congr_of_eventuallyEq
      filter_upwards [neighborhood hx] with y hy using ih.2 y hy
  have eq : inside (higher a k) = inside a := by unfold inside p281_l21; rw [(step k).1]
  refine ⟨(step k).1,fun x hx => ?_,fun K c j => ?_⟩
  · rw [(step k).2 x hx]
    exact ((theorem_9_4_9 _ _).1 (eq.symm ▸ hx)).hasSum
  · have t := theorem_9_4_10 c (show K ⊆ inside (higher a k) by rw [eq]; exact j)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε p
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp t ε p] with n hn x hx
    rw [(step k).2 x (j hx)]; exact hn x hx

-- 283:22-25 PowerDerivativeAtCenter
theorem p283_l22 (h : 0 < rad a) (k) : iteratedDeriv k (valueAt a) 0 = k.factorial*a k := by
  simpa [higher] using ((p283_l09 a k).2.1 0 (by change ↑‖(0:ℝ)‖₊ < rad a; simpa using h)).unique
    (atCenter (higher a k))

theorem representsNear {f : ℝ → ℝ} (p : 0 < r)
    (u : ∀ x : ℝ, |x| < r → seriesLimit (fun n => power a n x) (f x)) :
    0 < rad a ∧ valueAt a =ᶠ[𝓝 0] f := by
  let y := r/2
  have t : 0 < y := by unfold y; positivity
  have l := radiusBound (a := a) (x := y) ⟨_,u _ (by rw [abs_of_pos t]; unfold y; linarith)⟩
  refine ⟨lt_of_lt_of_le (by simp [t.ne']) l,?_⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos t) t] with x hx
  have b := abs_lt.mpr hx
  have c : x ∈ inside a := lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr
    (show ‖x‖₊ < ‖y‖₊ from by change ‖x‖ < ‖y‖; simpa [Real.norm_eq_abs,abs_of_pos t] using b)) l
  exact tendsto_nhds_unique ((theorem_9_4_9 _ _).1 c).hasSum.tendsto_sum_nat
    (u x (b.trans (by unfold y; linarith)))

-- 283:27-31 PowerSeriesUniqueness
theorem theorem_9_4_13 {f : ℝ → ℝ} (p : 0 < r)
    (u : ∀ x : ℝ, |x| < r → seriesLimit (fun n => power a n x) (f x))
    (v : ∀ x : ℝ, |x| < r → seriesLimit (fun n => power b n x) (f x)) : a = b := by
  obtain ⟨ha,e⟩ := representsNear p u
  obtain ⟨hb,d⟩ := representsNear p v
  have w (k) : iteratedDeriv k (valueAt a) =ᶠ[𝓝 0] iteratedDeriv k (valueAt b) := by
    induction k with
    | zero => simpa using e.trans d.symm
    | succ k ih => rw [iteratedDeriv_succ,iteratedDeriv_succ]; exact ih.deriv
  ext i
  exact mul_left_cancel₀ (by positivity : (i.factorial:ℝ) ≠ 0)
    (by rw [← p283_l22 ha,← p283_l22 hb]; exact (w i).self_of_nhds)

-- 387:34-34 ReflectionCoefficients
theorem hint_9_4_10 {f : ℝ → ℝ} (p : 0 < r)
    (u : ∀ x : ℝ, |x| < r → seriesLimit (fun n => power a n x) (f x))
    (e : ∀ x : ℝ, |x| < r → f x = f (-x)) : ∀ n, a n = (-1:ℝ)^n*a n := by
  have h : a = fun n => (-1:ℝ)^n*a n := by
    apply theorem_9_4_13 p u
    intro x hx
    rw [e x hx]
    have ht := u (-x) (by simpa using hx)
    convert ht using 1
    funext n; change _ = a n*(-x)^n; rw [neg_eq_neg_one_mul x,mul_pow]; ring
  exact congrFun h

-- 284:67-68 EvenPowerSeries
theorem exercise_9_4_10_corrected {f : ℝ → ℝ} (p : 0 < r)
    (u : ∀ x : ℝ, |x| < r → seriesLimit (fun n => power a n x) (f x))
    (e : ∀ x : ℝ, |x| < r → f x = f (-x)) (n : ℕ) (hn : Odd n) : a n = 0 := by
  have h := hint_9_4_10 p u e n
  rw [hn.neg_one_pow] at h; linarith

abbrev CompactGeometricPowerBound := @p281_l28
abbrev CompactGeometricMargin := @p282_l26
abbrev CompactPowerConvergence := @theorem_9_4_10
abbrev PowerContinuityAndIntegral := @theorem_9_4_11
abbrev RootGrowthIndexFactor := @exercise_9_4_8
abbrev BoundedRootsAfterWeighting := @p282_l52
abbrev PowerSeriesDerivative := @theorem_9_4_12
abbrev IteratedPowerDerivatives := @p283_l09
abbrev PowerDerivativeAtCenter := @p283_l22
abbrev PowerSeriesUniqueness := @theorem_9_4_13
abbrev ReflectionCoefficients := @hint_9_4_10
abbrev EvenPowerSeries := @exercise_9_4_10_corrected

end
end Bartle.RealAnalysis.Chapter09
